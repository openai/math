module
public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite

/-!
# Building Site coherence from charts
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {O : Type} [CommRing O]
namespace Chart

structure Cards (M : Type) [Mul M] where
  I : Type
  c : I → M
  both (x) : ∃ i, c i * x = x ∧ x * c i = x
  idem (i) : c i * c i = c i

variable {M N R : Type} [Semigroup M] [Semigroup N] [Semigroup R]

def Cards.prod (C : Cards M) (D : Cards N) : Cards (M × N) where
  I := C.I × D.I
  c p := (C.c p.1, D.c p.2)
  both x := by
    obtain ⟨i,h⟩ := C.both x.1
    obtain ⟨j,g⟩ := D.both x.2
    exact ⟨(i,j), Prod.ext h.1 g.1, Prod.ext h.2 g.2⟩
  idem p := Prod.ext (C.idem _) (D.idem _)

structure Step (C : Cards M) (F G : M → R) where
  f : C.I → R
  g : C.I → R
  fg (i) : f i * g i = G (C.c i)
  gf (i) : g i * f i = F (C.c i)
  round (i) : f i * F (C.c i) = f i
  round' (i) : g i * G (C.c i) = g i
  natural {x i j} : C.c i * x = x → x * C.c j = x → f i * F x = G x * f j

/-- Coherence on cofinal charts. -/
structure Atlas (D : Draft O) extends Cards D.R where
  e : I
  t : I → I → I
  ce : c e = D.e
  ct (i j) : c (t i j) = D.t (c i) (c j)
  l : Step toCards (D.t D.e) id
  r : Step toCards (fun x => D.t x D.e) id
  b : Step (toCards.prod toCards) (fun p => D.t p.1 p.2) (fun p => D.t p.2 p.1)
  a : Step (toCards.prod (toCards.prod toCards))
    (fun p => D.t (D.t p.1 p.2.1) p.2.2) (fun p => D.t p.1 (D.t p.2.1 p.2.2))
  symmetry (x y) : b.f (y,x) = b.g (x,y)
  pentagon (x y z w) :
    D.t (c x) (a.f (y,z,w)) * a.f (x,t y z,w) * D.t (a.f (x,y,z)) (c w) =
    a.f (x,y,t z w) * a.f (t x y,z,w)
  hexagon (x y z) :
    a.f (y,z,x) * b.f (x,t y z) * a.f (x,y,z) =
    D.t (c y) (b.f (x,z)) * a.f (y,x,z) * D.t (b.f (x,y)) (c z)
  triangle (x y) : D.t (c x) (l.f y) * a.f (x,e,y) = D.t (r.f x) (c y)
  le : l.f e = D.e
  re : r.f e = D.e
  be : b.f (e,e) = D.e
  ae : a.f (e,e,e) = D.e

namespace Step
variable {C : Cards M} {F G : M → R} (S : Step C F G)

def next (x : M) : R := S.f (C.both x).choose * F x

lemma next_r {x j} (h : x * C.c j = x) : S.next x = G x * S.f j :=
  S.natural (C.both x).choose_spec.1 h

lemma next_l {x i} (h : C.c i * x = x) : S.next x = S.f i * F x := by
  rw [S.next_r (C.both x).choose_spec.2,S.natural h (C.both x).choose_spec.2]

lemma next_c (i) : S.next (C.c i) = S.f i :=
  (S.next_l (C.idem i)).trans (S.round i)

def prev (x : M) : R := S.g (C.both x).choose * G x

lemma swap (hF : ∀ x y, F x * F y = F (x*y)) (hG : ∀ x y, G x * G y = G (x*y))
    {x i j} (hi : C.c i * x = x) (hj : x * C.c j = x) :
    S.g i * G x = F x * S.g j := by
  have eq := congrArg (fun z => S.g i * z * S.g j) (S.natural hi hj)
  rw [← mul_assoc (S.g _) (S.f _),S.gf,hF,hi,mul_assoc,mul_assoc,S.fg,hG,hj] at eq
  exact eq.symm

theorem between (hF : ∀ x y, F x * F y = F (x*y))
    (hG : ∀ x y, G x * G y = G (x*y)) :
    Between F G S.next S.prev := by
  have pr {x j} (hj : x * C.c j = x) : S.prev x = F x * S.g j :=
    S.swap hF hG (C.both x).choose_spec.1 hj
  have pl {x i} (hi : C.c i * x = x) : S.prev x = S.g i * G x :=
    (pr (C.both x).choose_spec.2).trans (S.swap hF hG hi (C.both x).choose_spec.2).symm
  constructor
  · intro x y
    obtain ⟨i,h,_⟩ := C.both x
    rw [S.next_l h,mul_assoc,hF,S.next_l (i:=i) (by rw [← mul_assoc,h])]
  · intro x y
    obtain ⟨i,_,h⟩ := C.both y
    rw [S.next_r h,← mul_assoc,hG,S.next_r (j:=i) (by rw [mul_assoc,h])]
  · intro x y
    obtain ⟨i,h,_⟩ := C.both x
    rw [pl h,mul_assoc,hG,pl (i:=i) (by rw [← mul_assoc,h])]
  · intro x y
    obtain ⟨i,_,h⟩ := C.both y
    rw [pr h,← mul_assoc,hF,pr (j:=i) (by rw [mul_assoc,h])]
  · intro x y
    obtain ⟨i,h,_⟩ := C.both x
    obtain ⟨j,_,e⟩ := C.both y
    rw [S.next_l h,pr e,← mul_assoc,mul_assoc _ (F x),hF,
      S.natural (i:=i) (j:=j) (by rw [← mul_assoc,h]) (by rw [mul_assoc,e]),
      mul_assoc,S.fg,hG,mul_assoc,e]
  · intro x y
    obtain ⟨i,h,_⟩ := C.both x
    obtain ⟨j,_,e⟩ := C.both y
    rw [pl h,S.next_r e,← mul_assoc,mul_assoc _ (G x),hG,
      S.swap hF hG (i:=i) (j:=j) (by rw [← mul_assoc,h]) (by rw [mul_assoc,e]),
      mul_assoc,S.gf,hF,mul_assoc,e]
abbrev Exact : Prop := Between F G S.next S.prev

end Step

structure Slice (x y a b : M) : Prop where
  right : y * a = x
  left : b * x = x

theorem Slice.mul {x y a b u v c : M} (h : Slice x y b c) (k : Slice u v a b) :
    Slice (x*u) (y*v) a c :=
  ⟨by rw [mul_assoc, k.right, ← h.right,mul_assoc,k.left],by rw [← mul_assoc,h.left]⟩

theorem Slice.tensor {D : Draft O} {x y u v a b c d : D.R}
    (h : Slice x y a b) (k : Slice u v c d) :
    Slice (D.t x u) (D.t y v) (D.t a c) (D.t b d) :=
  ⟨by rw [D.tt,h.right,k.right],by rw [D.tt,h.left,k.left]⟩

theorem Slice.eq {x y a b u v c : M} (h : Slice x y a b) (k : Slice u v a c)
    (e : y = v) : x = u := by rw [← h.right,e,k.right]

def On (C : Cards M) (x : M) (i : C.I) := Slice x (C.c i) x x

theorem On.pair {C : Cards M} {D : Cards N} {x y i j} (h : On C x i) (k : On D y j) :
    On (C.prod D) (x,y) (i,j) := ⟨Prod.ext h.1 k.1,Prod.ext h.2 k.2⟩

lemma Step.slice {C : Cards M} {F G : M → R} (S : Step C F G)
    (bet : Between F G S.next S.prev) {x i} (h : On C x i) :
    Slice (S.next x) (S.f i) (F x) (G x) :=
  ⟨(S.next_l h.1).symm,(bet.fl ..).trans (congrArg _ h.2)⟩

variable {D : Draft O}

namespace Atlas
variable (P : Atlas D)

lemma tensor_on {x y i j} (h : On P.toCards x i) (k : On P.toCards y j) :
    On P.toCards (D.t x y) (P.t i j) := by
  rw [On,P.ct]
  exact Slice.tensor h k

lemma pick {x} (hx : D.Obj x) : ∃ i, On P.toCards x i :=
  (P.both x).imp (fun _ h => ⟨h.1,D.idem hx⟩)

theorem lb : P.l.Exact :=
  P.l.between (fun _ _ => by rw [D.tt,D.idem D.obj_e]) (fun _ _ => rfl)

theorem rb : P.r.Exact :=
  P.r.between (fun _ _ => by rw [D.tt,D.idem D.obj_e]) (fun _ _ => rfl)

theorem bb : P.b.Exact :=
  P.b.between (fun _ _ => D.tt ..) (fun _ _ => D.tt ..)

theorem ab : P.a.Exact :=
  P.a.between (fun _ _ => by rw [D.tt,D.tt];rfl) (fun _ _ => by rw [D.tt,D.tt];rfl)


def Trio (M : Type) [Mul M] : Prop :=
  ∀ x y z : M, ∃ w, w * x = x ∧ w * y = y ∧ w * z = z

lemma trio_draft (D : Draft O) : Trio D.R := by
  intro x y z
  obtain ⟨u,_,⟨ux,_⟩,uy,_⟩ := D.units x y
  obtain ⟨w,_,⟨wu,_⟩,wz,_⟩ := D.units u z
  exact ⟨w,by rw [← ux,← mul_assoc,wu],by rw [← uy,← mul_assoc,wu],wz⟩

lemma trio_prod (m : Trio M) (n : Trio N) : Trio (M × N) := by
  intro x y z
  obtain ⟨u,a,b,c⟩ := m x.1 y.1 z.1
  obtain ⟨v,d,e,f⟩ := n x.2 y.2 z.2
  exact ⟨(u,v),Prod.ext a d,Prod.ext b e,Prod.ext c f⟩

theorem linear {F G a b : M → D.R} (t : Between F G a b) (h : Trio M)
    {x y z : M} {r : O} (w : F z = r • F x + F y) :
    a z = r • a x + a y := by
  obtain ⟨u,hx,hy,hz⟩ := h x y z
  rw [← hz, ← t.fr,w,mul_add,mul_smul_comm,t.fr,t.fr,hx,hy]

theorem rev {F G a b : M → R} (t : Between F G a b) : Between G F b a :=
  ⟨t.gr,t.gl,t.fr,t.fl,t.gf,t.fg⟩

def once {V : Type} [AddCommGroup V] [Module O V]
    (f : D.R → V) (h : ∀ (r : O) x y, f (r • x + y) = r • f x + f y) : D.R →ₗ[O] V where
  toFun := f
  map_add' x y := by simpa using h 1 x y
  map_smul' r x := by
    have hz : f 0 = 0 := by simpa using (h 1 0 0).symm
    simpa [hz] using h r x 0

def twice {V : Type} [AddCommGroup V] [Module O V]
    (f : D.R × D.R → V)
    (h : ∀ (r : O) x y z, f (r • x+y,z) = r • f (x,z) + f (y,z))
    (k : ∀ (r : O) x y z, f (x,r • y+z) = r • f (x,y) + f (x,z)) :=
  once (D:=D) (fun x => once (D:=D) (fun y => f (x,y)) (fun r => k r x)) (fun r x y => by ext z; rw [LinearMap.add_apply,LinearMap.smul_apply]; exact h ..)

def thrice {V : Type} [AddCommGroup V] [Module O V]
    (f : D.R × D.R × D.R → V)
    (h : ∀ (r : O) x y z w, f (r • x+y,z,w) = r • f (x,z,w) + f (y,z,w))
    (k : ∀ (r : O) x y z w, f (x,r • y+z,w) = r • f (x,y,w) + f (x,z,w))
    (l : ∀ (r : O) x y z w, f (x,y,r • z+w) = r • f (x,y,z) + f (x,y,w)) :=
  once (D:=D) (fun x => twice (D:=D) (fun p => f (x,p)) (fun r => k r x) (fun r => l r x))
    (fun r x y => by ext z w; simp only [LinearMap.add_apply,LinearMap.smul_apply]; exact h ..)

def site : Site O where
  toDraft := D
  L := once P.l.next (fun _ _ _ => linear P.lb (trio_draft D) (by simp))
  Linv := once P.l.prev (fun _ _ _ => linear (rev P.lb) (trio_draft D) rfl)
  Rho := once P.r.next (fun _ _ _ => linear P.rb (trio_draft D) (by simp))
  Rinv := once P.r.prev (fun _ _ _ => linear (rev P.rb) (trio_draft D) rfl)
  B := by
    refine twice P.b.next ?_ ?_
    all_goals
      intros; exact linear P.bb (trio_prod (trio_draft D) (trio_draft D)) (by simp)
  A := by
    have t := trio_prod (trio_draft D) (trio_prod (trio_draft D) (trio_draft D))
    refine thrice P.a.next ?_ ?_ ?_
    all_goals intros; exact linear P.ab t (by simp)
  Ainv := by
    have t := trio_prod (trio_draft D) (trio_prod (trio_draft D) (trio_draft D))
    refine thrice P.a.prev ?_ ?_ ?_
    all_goals intros; exact linear (rev P.ab) t (by simp)
  left := P.lb
  right := P.rb
  assoc := P.ab
  Le := (congrArg P.l.next P.ce.symm).trans ((P.l.next_c _).trans P.le)
  Re := (congrArg P.r.next P.ce.symm).trans ((P.r.next_c _).trans P.re)
  Be := (congrArg P.b.next (Prod.ext P.ce.symm P.ce.symm)).trans
    ((P.b.next_c (P.e,P.e)).trans P.be)
  Ae := (congrArg P.a.next (Prod.ext P.ce.symm (Prod.ext P.ce.symm P.ce.symm))).trans
    ((P.a.next_c (P.e,P.e,P.e)).trans P.ae)
  braid := by
    have h : (fun x : D.R × D.R => P.b.next (x.2,x.1)) = P.b.prev := by
      funext x
      let j := (P.toCards.prod P.toCards).both x
      let i : (P.toCards.prod P.toCards).I := j.choose
      have hi : (P.c i.1 * x.1,P.c i.2 * x.2) = x := j.choose_spec.1
      rw [P.b.next_l (i:=(i.2,i.1)) (show _ from congrArg Prod.swap hi),P.symmetry]
      rfl
    show Between _ _ P.b.next (fun x => P.b.next (x.2,x.1))
    rw [h]
    exact P.bb
  triangle := by
    have he : On P.toCards D.e P.e := by
      rw [On,P.ce]
      exact ⟨D.idem D.obj_e,D.idem D.obj_e⟩
    intro x y hx hy
    obtain ⟨i,a⟩ := P.pick hx
    obtain ⟨j,b⟩ := P.pick hy
    exact ((Slice.tensor a (P.l.slice P.lb b)).mul
      (P.a.slice P.ab (a.pair (he.pair b)))).eq
      (Slice.tensor (P.r.slice P.rb a) b)
      (P.triangle i j)
  pentagon := by
    intro x y z w hx hy hz hw
    obtain ⟨i,a⟩ := P.pick hx
    obtain ⟨j,b⟩ := P.pick hy
    obtain ⟨k,c⟩ := P.pick hz
    obtain ⟨l,d⟩ := P.pick hw
    exact
      (((Slice.tensor a (P.a.slice P.ab (b.pair (c.pair d)))).mul
        (P.a.slice P.ab (a.pair ((P.tensor_on b c).pair d)))).mul
        (Slice.tensor (P.a.slice P.ab (a.pair (b.pair c))) d)).eq
      ((P.a.slice P.ab (a.pair (b.pair (P.tensor_on c d)))).mul
        (P.a.slice P.ab ((P.tensor_on a b).pair (c.pair d))))
      (P.pentagon i j k l)
  hexagon := by
    intro x y z hx hy hz
    obtain ⟨i,a⟩ := P.pick hx
    obtain ⟨j,b⟩ := P.pick hy
    obtain ⟨k,c⟩ := P.pick hz
    exact
      (((P.a.slice P.ab (b.pair (c.pair a))).mul
        (P.b.slice P.bb (a.pair (P.tensor_on b c)))).mul
        (P.a.slice P.ab (a.pair (b.pair c)))).eq
      (((Slice.tensor b (P.b.slice P.bb (a.pair c))).mul
        (P.a.slice P.ab (b.pair (a.pair c)))).mul
        (Slice.tensor (P.b.slice P.bb (a.pair b)) c))
      (P.hexagon i j k)

theorem site_l (i) : P.site.L (P.c i) = P.l.f i := P.l.next_c i
theorem site_r (i) : P.site.Rho (P.c i) = P.r.f i := P.r.next_c i
theorem site_b (i j) : P.site.B (P.c i) (P.c j) = P.b.f (i,j) := P.b.next_c (i,j)
theorem site_a (i j k) :
    P.site.A (P.c i) (P.c j) (P.c k) = P.a.f (i,j,k) :=
  P.a.next_c (i,j,k)
