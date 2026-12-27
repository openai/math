module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Linear

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-!
Compute in a symplectic plane plus orthogonal complement.
Describe stabilizer elements explicitly.
-/

abbrev Big (V : Type*) := ZMod q × ZMod q × V

variable {q} {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
  (e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q)

def plus : Big q V →ₗ[ZMod q] Big q V →ₗ[ZMod q] ZMod q where
  toFun x :=
    { toFun := fun y => x.1 * y.2.1 - x.2.1 * y.1 + e x.2.2 y.2.2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  map_add' := by intros; refine LinearMap.ext fun _ => ?_; simp; ring
  map_smul' := by intros; refine LinearMap.ext fun _ => ?_; simp; ring

lemma plus_at (x y : Big q V) :
    plus e x y = x.1 * y.2.1 - x.2.1 * y.1 + e x.2.2 y.2.2 := rfl

variable {e}

lemma left_nd (alt : e.IsAlt) (h : e.SeparatingLeft) : e.Nondegenerate :=
  ⟨h, fun v hv => h v (fun w => alt.eq_iff.mpr (hv w))⟩

lemma plus_alt (alt : e.IsAlt) : (plus e).IsAlt := by
  intro x
  rw [plus_at, alt]
  ring

lemma plus_nd (alt : e.IsAlt) (nd : e.Nondegenerate) : (plus e).Nondegenerate := by
  apply left_nd (plus_alt alt)
  intro v h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [plus_at] using h (0,1,0)
  · simpa [plus_at] using h (1,0,0)
  · exact nd.1 _ fun u => by simpa [plus_at] using h (0,0,u)

/-- Split off one symplectic plane. -/
lemma split_law [Finite V] (alt : e.IsAlt) (nd : e.Nondegenerate)
    (g : ℕ) (hg : finrank (ZMod q) V = 2 * (g+1)) :
    ∃ (W : Submodule (ZMod q) V) (d : W →ₗ[ZMod q] W →ₗ[ZMod q] ZMod q),
      d.IsAlt ∧ d.Nondegenerate ∧ finrank (ZMod q) W = 2 * g ∧
      law e = law (plus d) := by
  have : Nontrivial V := (Module.finrank_pos_iff (R := ZMod q)).mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨y,h⟩ := partner nd hx
  have h' : e y x = -1 := by rw [← alt.neg, h]
  let W := (e x).ker ⊓ (e y).ker
  let d := e.compl₁₂ W.subtype W.subtype
  have ax (w : W) : e x w.val = 0 := w.prop.1
  have ay (w : W) : e y w.val = 0 := w.prop.2
  have bx (w : W) : e w.val x = 0 := alt.eq_iff.mpr (ax w)
  have by' (w : W) : e w.val y = 0 := alt.eq_iff.mpr (ay w)
  let L : Big q W →ₗ[ZMod q] V := {
    toFun := fun p => p.1 • x + p.2.1 • y + p.2.2.val
    map_add' := by intros; simp [add_smul]; abel
    map_smul' := by intros; simp [mul_smul]
  }
  have inj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    rintro ⟨a,b,w⟩ he
    have ha : a = 0 := by
      simpa [L,h',alt y,ay] using congrArg (e y) he
    have hb : b = 0 := by
      simpa [L,h,alt x,ax] using congrArg (e x) he
    subst a b
    have hw : w = 0 := Subtype.ext (by simpa [L] using he)
    subst w
    rfl
  have surj : Surjective L := by
    intro v
    let a := -(e y v)
    let b := e x v
    let w := v - (a • x + b • y)
    have hw : w ∈ W :=
      ⟨LinearMap.mem_ker.mpr (by simp [w,alt x,h,b]),
       LinearMap.mem_ker.mpr (by simp [w,alt y,h',a])⟩
    exact ⟨(a,b,⟨w,hw⟩), add_sub_cancel _ _⟩
  let E := LinearEquiv.ofBijective L ⟨inj,surj⟩
  have alt' : d.IsAlt := fun _ => alt _
  refine ⟨W,d,alt',?_,?_,?_⟩
  · apply left_nd alt'
    intro w hw
    change ∀ s : W, e w.val s.val = 0 at hw
    refine Subtype.ext (nd.1 w.val fun v => ?_)
    obtain ⟨p,rfl⟩ := surj v
    simp [L,bx,by',hw]
  · have r := E.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at r
    omega
  · ext f
    refine (law_match E (e := plus d) (d := e) ?_ f).symm
    intro u v
    rw [plus_at]
    change e (L u) (L v) = _ + e u.2.2.val v.2.2.val
    simp [L,h,h',alt x,alt y,ax,ay,bx,by']
    ring

lemma toIso [Finite V] (nd : e.Nondegenerate) (L : V →ₗ[ZMod q] V)
    (h : ∀ x y, e (L x) (L y) = e x y) :
    ∃ m : Sp e, ∀ x, m.val x = L x := by
  have hi : Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => nd.1 x (fun y => by rw [← h, hx]; simp)
  exact ⟨⟨LinearEquiv.ofBijective L ((Finite.injective_iff_bijective).mp hi), h⟩, fun _ => rfl⟩

def act (m : Sp e) (v : V) (c : ZMod q) : Big q V →ₗ[ZMod q] Big q V where
  toFun x := (x.1 + c*x.2.1 + e v (m.val x.2.2), x.2.1, m.val x.2.2 + x.2.1 • v)
  map_add' := by intros; simp [add_smul, mul_add]; constructor <;> abel
  map_smul' := by intros; simp [mul_smul]; ring

lemma act_iso (alt : e.IsAlt) (m : Sp e) (v : V) (c : ZMod q)
    (x y : Big q V) :
    plus e (act m v c x) (act m v c y) = plus e x y := by
  simp [plus_at, act, m.prop, alt v, ← alt.neg v (m.val x.2.2)]
  ring

lemma act_inj {m n : Sp e} {v w : V} {b c : ZMod q}
    (h : ∀ x, act m v b x = act n w c x) :
    (m,v,b) = (n,w,c) := by
  have mn : m = n := by
    ext x
    simpa [act] using congrArg (·.2.2) (h (0,0,x))
  have z : b = c ∧ v = w := by simpa [act] using h (0,1,0)
  rw [mn, z.1, z.2]

variable [Finite V]

lemma act_surj (nd : e.Nondegenerate) (n : Sp (plus e))
    (hn : n.val (1,0,0) = (1,0,0)) :
    ∃ m v c, ∀ x, n.val x = act (e := e) m v c x := by
  have row (x) : (n.val x).2.1 = x.2.1 := by
    simpa [hn,plus_at] using n.prop (1,0,0) x
  let L : V →ₗ[ZMod q] V :=
    (LinearMap.snd _ _ _).comp <|
    (LinearMap.snd _ _ _).comp <|
    n.val.toLinearMap.comp <|
    (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)
  obtain ⟨m,hm⟩ := toIso nd L (fun x y => by
    change e (n.val (0,0,x)).2.2 (n.val (0,0,y)).2.2 = _
    simpa [plus_at,row] using n.prop (0,0,x) (0,0,y))
  change ∀ w, m.val w = (n.val (0,0,w)).2.2 at hm
  let y := n.val (0,1,0)
  let v := y.2.2
  let c := y.1
  have hy : n.val (0,1,0) = (c,1,v) := Prod.ext rfl (Prod.ext (row _) rfl)
  have fst (w) : (n.val (0,0,w)).1 = e v (m.val w) := by
    have k := n.prop (0,1,0) (0,0,w)
    simp [hy,plus_at,row,← hm] at k
    linear_combination -k
  have col (w) : n.val (0,0,w) = (e v (m.val w),0,m.val w) :=
    Prod.ext (fst w) (Prod.ext (row _) (hm w).symm)
  refine ⟨m,v,c, fun x => ?_⟩
  conv_lhs =>
    rw [show x = x.1 • (1,0,0) + x.2.1 • (0,1,0) + (0,0,x.2.2) by simp]
  rw [map_add, map_add, map_smul, map_smul, hn, hy, col]
  simp [act, mul_comm, add_comm]

/-- Stabilizer of a vector, parametrized bijectively;
`act` is the explicit formula for the transformation. -/
lemma stabilizer (alt : e.IsAlt) (nd : e.Nondegenerate) :
    ∃ E : (Sp e × V × ZMod q) ≃ keeper (plus e) (1,0,0),
      ∀ m v c x, (E (m,v,c)).val.val x = act m v c x := by
  have h (p : Sp e × V × ZMod q) :
      ∃ n : keeper (plus e) (1,0,0), ∀ x, n.val.val x = act p.1 p.2.1 p.2.2 x := by
    obtain ⟨n,hn⟩ := toIso (plus_nd alt nd) _ (act_iso alt p.1 p.2.1 p.2.2)
    exact ⟨⟨n, by rw [hn]; simp [act]⟩, hn⟩
  choose f hf using h
  have bij : Bijective f := by
    constructor
    · intro p r eqn
      exact act_inj (fun x => (hf p x).symm.trans (by rw [eqn, hf]))
    · intro n
      obtain ⟨m,v,c,e⟩ := act_surj nd n.val n.prop
      refine ⟨(m,v,c), Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))⟩
      rw [hf, e]
  exact ⟨.ofBijective f bij, fun _ _ _ => hf _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
