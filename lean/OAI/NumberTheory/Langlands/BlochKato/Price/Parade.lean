module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Chart.ExtendSite

/-!
# Site coherence along generators
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {O : Type} [CommRing O]

/-- Set up coherence on D via map from source A, not assumed linear. -/
structure Parade (A : Site O) (D : Draft O) where
  i : A.R → D.R
  mul (x y) : i x * i y = i (x*y)
  t (x y) : D.t (i x) (i y) = i (A.t x y)
  e : i A.e = D.e

namespace Parade

variable {A : Site O} {D : Draft O} (P : Parade A D)

/-- Morphism between chart labels -/
structure Map (p q : A.R) (x : D.R) : Prop where
  source : A.Obj p
  target : A.Obj q
  right : x * P.i p = x
  left : P.i q * x = x

structure Good : Prop where
  both (x : D.R) : ∃ p, A.Obj p ∧ P.i p * x = x ∧ x * P.i p = x
  L {p p' x} : P.Map p p' x →
    P.i (A.L p') * D.t D.e x = x * P.i (A.L p)
  Rho {p p' x} : P.Map p p' x →
    P.i (A.Rho p') * D.t x D.e = x * P.i (A.Rho p)
  B {p p' q q' x y} : P.Map p p' x → P.Map q q' y →
    P.i (A.B p' q') * D.t x y = D.t y x * P.i (A.B p q)
  assoc {p p' q q' r r' x y z} : P.Map p p' x → P.Map q q' y → P.Map r r' z →
    P.i (A.A p' q' r') * D.t (D.t x y) z = D.t x (D.t y z) * P.i (A.A p q r)

variable (h : P.Good)

open Chart

def cards (h : P.Good) : Cards D.R where
  I := {p // A.Obj p}
  c p := P.i p.val
  idem p := by rw [P.mul,A.idem p.2]
  both x := by
    obtain ⟨p,hp,hn⟩ := h.both x
    exact ⟨⟨p,hp⟩,hn⟩

/-- Auxiliary general recipe (C may be products of chart families). -/
def step {M N : Type} [Semigroup M] [Semigroup N]
    (C : Cards M) (F G : M → D.R) (p : C.I → N) (hp : ∀ i, p i * p i = p i)
    {F₀ G₀ a b : N → A.R} (t : Between F₀ G₀ a b)
    (hf : ∀ i, F (C.c i) = P.i (F₀ (p i))) (hg : ∀ i, G (C.c i) = P.i (G₀ (p i)))
    (nat : ∀ {x i j}, C.c i * x = x → x * C.c j = x →
      P.i (a (p i)) * F x = G x * P.i (a (p j))) :
    Step C F G where
  f i := P.i (a (p i))
  g i := P.i (b (p i))
  fg i := by rw [P.mul,t.fg,hp,hg]
  gf i := by rw [P.mul,t.gf,hp,hf]
  round i := by rw [hf,P.mul,t.fr,hp]
  round' i := by rw [hg,P.mul,t.gr,hp]
  natural := nat

def atlas (h : P.Good) : Atlas D where
  toCards := P.cards h
  e := ⟨_, A.obj_e⟩
  t p q := ⟨_, A.obj_t p.2 q.2⟩
  ce := P.e
  ct p q := (P.t ..).symm
  l := P.step _ _ _ Subtype.val (fun p => A.idem p.2) A.left
    (fun _ => by rw [← P.e]; exact P.t ..) (fun _ => rfl)
    (fun {_ p q} hp hq => h.L ⟨q.2,p.2,hq,hp⟩)
  r := P.step _ _ _ Subtype.val (fun p => A.idem p.2) A.right
    (fun _ => by rw [← P.e]; exact P.t ..) (fun _ => rfl)
    (fun {_ p q} hp hq => h.Rho ⟨q.2,p.2,hq,hp⟩)
  b := P.step _ _ _ (fun p => (p.1.1,p.2.1))
    (fun p => Prod.ext (A.idem p.1.2) (A.idem p.2.2))
    A.braid (fun _ => P.t ..) (fun _ => P.t ..)
    (fun {_ p q} hp hq => h.B
      ⟨q.1.2,p.1.2,congrArg Prod.fst hq,congrArg Prod.fst hp⟩
      ⟨q.2.2,p.2.2,congrArg Prod.snd hq,congrArg Prod.snd hp⟩)

  a := P.step _ _ _ (fun p => (p.1.1,p.2.1.1,p.2.2.1))
    (fun p => Prod.ext (A.idem p.1.2)
      (Prod.ext (A.idem p.2.1.2) (A.idem p.2.2.2)))
    A.assoc (fun _ => by rw [← P.t,← P.t];rfl) (fun _ => by rw [← P.t,← P.t];rfl)
    (fun {_ p q} hp hq => h.assoc
      ⟨q.1.2,p.1.2,congrArg Prod.fst hq,congrArg Prod.fst hp⟩
      ⟨q.2.1.2,p.2.1.2,congrArg (Prod.fst ∘ Prod.snd) hq,congrArg (Prod.fst ∘ Prod.snd) hp⟩
      ⟨q.2.2.2,p.2.2.2,congrArg (Prod.snd ∘ Prod.snd) hq,congrArg (Prod.snd ∘ Prod.snd) hp⟩)
  symmetry _ _ := rfl
  triangle x y := by
    simpa only [← P.mul, ← P.t] using! congrArg P.i (A.triangle x.2 y.2)
  pentagon x y z w := by
    simpa only [← P.mul, ← P.t] using! congrArg P.i (A.pentagon x.2 y.2 z.2 w.2)
  hexagon x y z := by
    simpa only [← P.mul, ← P.t] using! congrArg P.i (A.hexagon x.2 y.2 z.2)
  le := (congrArg P.i A.Le).trans P.e
  re := (congrArg P.i A.Re).trans P.e
  be := (congrArg P.i A.Be).trans P.e
  ae := (congrArg P.i A.Ae).trans P.e

def site (h : P.Good) : Site O := (P.atlas h).site

private theorem fix (x : A.R) : ∃ p, A.Obj p ∧ p*x=x := by
  obtain ⟨p,hp,⟨e,_⟩,_⟩ := A.units x x
  exact ⟨p,hp,e⟩

theorem L (x) : (P.site h).L (P.i x) = P.i (A.L x) := by
  obtain ⟨p,hp,e⟩ := fix x
  refine ((P.atlas h).l.next_l (i:=⟨p,hp⟩) ((P.mul p x).trans (congrArg _ e))).trans ?_
  change P.i (A.L p) * D.t _ _ = _
  rw [← P.e,P.t,P.mul,A.left.fr,e]

theorem Rho (x) : (P.site h).Rho (P.i x) = P.i (A.Rho x) := by
  obtain ⟨p,hp,e⟩ := fix x
  refine ((P.atlas h).r.next_l (i:=⟨p,hp⟩) ((P.mul p x).trans (congrArg _ e))).trans ?_
  change P.i (A.Rho p) * D.t _ _ = _
  rw [← P.e,P.t,P.mul,A.right.fr,e]

theorem B (x y) : (P.site h).B (P.i x) (P.i y) = P.i (A.B x y) := by
  obtain ⟨p,hp,e⟩ := fix x
  obtain ⟨q,hq,f⟩ := fix y
  refine ((P.atlas h).b.next_l (i:=(⟨p,hp⟩,⟨q,hq⟩)) (x:=(P.i x,P.i y))
    (Prod.ext ((P.mul p x).trans (congrArg _ e))
      ((P.mul q y).trans (congrArg _ f)))).trans ?_
  change P.i (A.B p q) * D.t (P.i x) (P.i y) = _
  rw [P.t,P.mul]
  exact congrArg _ ((A.braid.fr (p,q) (x,y)).trans (by simp [e,f]))

theorem assoc (x y z) :
    (P.site h).A (P.i x) (P.i y) (P.i z) = P.i (A.A x y z) := by
  obtain ⟨p,hp,e⟩ := fix x
  obtain ⟨q,hq,f⟩ := fix y
  obtain ⟨r,hr,g⟩ := fix z
  refine ((P.atlas h).a.next_l (i:=(⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩)) (x:=(P.i x,P.i y,P.i z))
    (Prod.ext ((P.mul p x).trans (congrArg _ e))
      (Prod.ext ((P.mul q y).trans (congrArg _ f))
        ((P.mul r z).trans (congrArg _ g))))).trans ?_
  change P.i (A.A p q r) * D.t (D.t (P.i x) (P.i y)) (P.i z) = _
  rw [P.t,P.t,P.mul]
  exact congrArg _ ((A.assoc.fr (p,q,r) (x,y,z)).trans (by simp [e,f,g]))

/-- Generation by the image. -/
def Spans : Prop :=
  ∀ r : D.R → Prop, (∀ x, r (P.i x)) → (∀ x y, r x → r y → r (x+y)) →
  (∀ (c : O) x, r x → r (c • x)) → ∀ x, r x

variable {P}

lemma Spans.both (s : P.Spans) :
    ∀ x, ∃ p, A.Obj p ∧ P.i p * x = x ∧ x * P.i p = x := by
  apply s
  · intro x
    obtain ⟨p,hp,⟨l,r⟩,_⟩ := A.units x x
    exact ⟨p,hp, by rw [P.mul,l], by rw [P.mul,r]⟩
  · rintro x y ⟨p,_,l,r⟩ ⟨q,_,u,v⟩
    obtain ⟨w,hw,⟨a,b⟩,c,d⟩ := A.units p q
    refine ⟨w,hw,?_,?_⟩
    · rw [← l,← u,mul_add,← mul_assoc,← mul_assoc _ _ y,P.mul,P.mul,a,c]
    · rw [← r,← v,add_mul,mul_assoc,mul_assoc,P.mul,P.mul,b,d]
  · rintro c x ⟨p,hp,l,r⟩
    exact ⟨p,hp, by rw [mul_smul_comm,l], by rw [smul_mul_assoc,r]⟩

@[elab_as_elim]
lemma Spans.axis (s : P.Spans) {p q} (x) (hx : P.Map p q x)
    {motive : D.R → Prop}
    (scale : ∀ (c : O) v, motive v → motive (c • v))
    (add : ∀ v w, motive v → motive w → motive (v+w))
    (point : ∀ a, a*p=a → q*a=a → motive (P.i a)) : motive x := by
  have : ∀ v, motive (P.i q * v * P.i p) := by
    apply s
    · intro a
      rw [P.mul,P.mul]
      exact point _ (by rw [mul_assoc,A.idem hx.source])
        (by rw [← mul_assoc,← mul_assoc,A.idem hx.target])
    · intro v w hv hw
      rw [mul_add,add_mul]
      exact add _ _ hv hw
    · intro c v hv
      rw [mul_smul_comm,smul_mul_assoc]
      exact scale _ _ hv
  simpa only [hx.left,hx.right] using this x

theorem Spans.good (s : P.Spans) : P.Good where
  both := s.both
  L := by
    intro p p' x hx
    refine s.axis x hx ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro u ur ul
    simp only [← P.e,P.t,P.mul]
    refine congrArg P.i ((A.left.fr p' u).trans (Eq.trans ?_ (A.left.fl u p).symm))
    simp [ur,ul]
  Rho := by
    intro p p' x hx
    refine s.axis x hx ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro u ur ul
    simp only [← P.e,P.t,P.mul]
    refine congrArg P.i ((A.right.fr p' u).trans (Eq.trans ?_ (A.right.fl u p).symm))
    simp [ur,ul]
  B := by
    intro p p' q q' x y hx hy
    refine s.axis x hx ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro u ur ul
    refine s.axis y hy ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro v vr vl
    simp only [P.t,P.mul]
    refine congrArg P.i ((A.braid.fr (p',q') (u,v)).trans (Eq.trans ?_ (A.braid.fl (u,v) (p,q)).symm))
    simp [ur,ul,vr,vl]
  assoc := by
    intro p p' q q' r r' x y z hx hy hz
    refine s.axis x hx ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro u ur ul
    refine s.axis y hy ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro v vr vl
    refine s.axis z hz ?_ ?_ ?_
    · intro c t e; simp [mul_smul_comm,smul_mul_assoc,e]
    · intro t t' e f; simp [add_mul,mul_add,e,f]
    intro w wr wl
    simp only [P.t,P.mul]
    refine congrArg P.i ((A.assoc.fr (p',q',r') (u,v,w)).trans (Eq.trans ?_ (A.assoc.fl (u,v,w) (p,q,r)).symm))
    simp [ur,ul,vr,vl,wr,wl]
