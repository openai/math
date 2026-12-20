module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sprout
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Tube

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation.Sprout

variable {X S T Y D Z K : Scheme.{0}} {L : X.Line} {x : X.Raw}
    {s : X ⟶ S} {r : T ⟶ S} {δ : Gauge T}
    {f : Y ⟶ X} {b : Y ⟶ T} {y : Y.Raw}
    {d : D ⟶ X}

/-- After choosing local frames, simplified behavior over δ=0. -/
structure Axis (x : X.Raw) (s : X ⟶ S) (r : T ⟶ S) (δ : Gauge T)
    (f : Y ⟶ X) (b : Y ⟶ T) (η : Y.Raw) : Prop where
  reg : (1 : Y.Line).Reg η
  ext {Z : Scheme} {a a' : Z ⟶ Y} :
    a ≫ f = a' ≫ f → a ≫ b = a' ≫ b → a.rawMap η = a'.rawMap η → a = a'
  lift {Z : Scheme} (a : Z ⟶ X) (c : Z ⟶ T) {z}
    (w : a ≫ s = c ≫ r) (ha : a.rawMap x = 0) (hc : c.rawMap δ.t = 0)
    (reg : (1 : Z.Line).Reg z) :
    ∃ g : Z ⟶ Y, g ≫ f = a ∧ g ≫ b = c ∧ g.rawMap η = z

lemma frame (h : L.Isomorphic 1) : ∃ v : X.Rawˣ, L.Reg (v : X.Raw) := by
  obtain ⟨v,e⟩ := h.symm
  rw [mul_one] at e
  exact ⟨v, e ▸ LineBundle.reg_principal _ _⟩

lemma axis_of_frames (sp : Sprout L x s r δ f b y)
    (hl : L.Isomorphic 1) (hδ : δ.L.Isomorphic 1) :
    ∃ η, Associated y η ∧ Axis x s r δ f b η := by
  obtain ⟨v,hv⟩ := frame (L := L⁻¹) (by simpa using hl.inv)
  obtain ⟨w,hw⟩ := frame hδ
  let u := f.rawMap v * b.rawMap w
  have hu : IsUnit u := (v.isUnit.map _).mul (w.isUnit.map _)
  refine ⟨y * u, ⟨hu.unit,rfl⟩, ?_, ?_, ?_⟩
  · convert sp.reg.mul ((hv.pull f).mul (hw.pull b)) using 1
    rw [map_inv, mul_comm _ (b.lineMap δ.L), ← div_eq_mul_inv, div_mul_div_cancel,div_self']
  · intro Z a a' e g he
    have eq : a.rawMap u = a'.rawMap u := by
      simp only [u, map_mul, ← raw_comp,e,g]
    rw [map_mul,map_mul _ y u,eq] at he
    exact sp.ext e g ((hu.map _).mul_left_inj.mp he)
  · intro Z a c z e ha hc hz
    let v' := a.rawMap v * c.rawMap w
    have h' : IsUnit v' := (v.isUnit.map _).mul (w.isUnit.map _)
    have hr := (hv.pull a).mul (hw.pull c)
    change (_ * _ : Z.Line).Reg (h'.unit : Z.Raw) at hr
    have hr := hz.mul hr.inv
    rw [one_mul, mul_inv, map_inv,inv_inv, ← div_eq_mul_inv] at hr
    obtain ⟨g,h1,h2,h3⟩ := sp.lift a c _ e (by rw [hc,ha,zero_mul]) hr
    have eq : g.rawMap u = h'.unit := by
      simp only [u,map_mul, ← raw_comp,h1,h2]
      rfl
    exact ⟨g,h1,h2,by rw [map_mul,h3,eq,mul_assoc,Units.inv_mul,mul_one]⟩

private lemma single {η} (h : Axis x s r δ f b η)
    (d : D ⟶ X) [Mono d] (dx : d.rawMap x = 0)
    {l : K ⟶ D} {c : K ⟶ T} (sq : IsPullback l c (d ≫ s) r)
    {t : T.Raw} (dvd : t ∣ δ.t)
    {i : Z ⟶ Y} (hi : Single (b.rawMap t) i)
    (j : Z ⟶ Cylinder K) (ax : i.rawMap η = j.rawMap (axis K))
    (base : i ≫ b = j ≫ run K ≫ c)
    (comp : ∀ {U} (m : U ⟶ Z), (m ≫ i).rawMap (b.rawMap t) = 0 →
      m ≫ i ≫ f = m ≫ j ≫ run K ≫ l ≫ d) :
    Single ((run K ≫ c).rawMap t) j := by
  intro U a z
  rw [← raw_comp] at z
  obtain ⟨g,w,bg,e⟩ := h.lift (a ≫ run K ≫ l ≫ d) (a ≫ run K ≫ c)
    (by simp only [Category.assoc,sq.w])
    (by simp only [raw_comp,dx,map_zero])
    (zero_dvd_iff.mp (z ▸ map_dvd (a ≫ run K ≫ c).rawMap dvd))
    (by simpa using (Cylinder.reg K).pull a)
  have gz : g.rawMap (b.rawMap t) = 0 := by rw [← raw_comp,bg,z]
  obtain ⟨m,hm,uniq⟩ := hi g gz
  refine ⟨m, Cylinder.ext (sq.hom_ext ((cancel_mono d).mp ?_) ?_) ?_,?_⟩
  · simp only [Category.assoc]
    rw [← comp m (by rw [hm,gz]),← Category.assoc,hm,w]
  · simp only [Category.assoc]
    rw [← base,← Category.assoc,hm,bg]
  · rw [raw_comp,← ax,← raw_comp, hm,e]
  · intro n hn
    have bn : (n ≫ i) ≫ b = a ≫ run K ≫ c := by
      rw [Category.assoc, base, ← Category.assoc, hn]
    have zn : (n ≫ i).rawMap (b.rawMap t) = 0 := by rw [← raw_comp,bn,z]
    refine uniq n (h.ext ?_ (bn.trans bg.symm) ?_)
    · rw [Category.assoc, comp n zn, ← Category.assoc, hn,w]
    · rw [raw_comp, ax, ← raw_comp, hn,e]

/-- Tubular comparison on an affine chart of the original space,
under deep-enough dilation. The level depends only on the lifting
threshold of the boundary chart. -/
lemma tube
    [IsLocallyNoetherian T] [IsAffine Y]
    [LocallyOfFiniteType s] [LocallyOfFiniteType b]
    (sp : Sprout L x s r δ f b y)
    (hl : L.Isomorphic 1) (hδ : δ.L.Isomorphic 1)
    {p : S.Raw} {P : S.Line} (hp : P.Reg p)
    (reg : ∀ z, IsRegular (b.rawMap (r.rawMap p) z))
    (hd : d.IsHypersurface x)
    {n : ℕ} (hn : 0 < n) (lift : Lifts (d ≫ s) p n)
    (dvd : (r.rawMap p) ^ n ∣ δ.t) :
    Tube (r.rawMap p) b y := by
  have := hd.closed
  obtain ⟨η,hy,hη⟩ := sp.axis_of_frames hl hδ
  have reg' (z) : IsRegular ((b ≫ r).rawMap p z) := by rw [raw_comp]; exact reg z
  obtain ⟨B,q,hq⟩ := ((hp.pull (b ≫ r)).pow n).exists_isHypersurface
  have z : q.rawMap (b.rawMap δ.t) = 0 := by
    have h := map_dvd q.rawMap (map_dvd b.rawMap dvd)
    rwa [map_pow,← raw_comp, hq.eq_zero,zero_dvd_iff] at h
  obtain ⟨m,hm⟩ := hd.lift (q ≫ f) (by rw [raw_comp,sp.eq,map_mul,z,zero_mul])
  obtain ⟨Z,i,w,et,hi,e,cl⟩ := lift _ reg' _ hq m
    (by rw [← Category.assoc,hm,Category.assoc,sp.w])
  rw [raw_comp] at hi
  have sq := IsPullback.of_hasPullback (d ≫ s) r
  let c := pullback.snd (d ≫ s) r
  obtain ⟨a,h1,h2⟩ := sq.exists_lift w (i ≫ b) (e.trans (Category.assoc ..).symm)
  obtain ⟨j,hj,hax⟩ := Cylinder.lift a (by simpa using hη.reg.pull i)
  have base : i ≫ b = j ≫ run _ ≫ c := by rw [← Category.assoc,hj,h2]
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ b)
  have := LocallyOfFiniteType.isLocallyNoetherian (run _ ≫ c)
  have : LocallyOfFiniteType (j ≫ run _ ≫ c) := by rw [← base]; infer_instance
  have := locallyOfFiniteType_of_comp j (run _ ≫ c)
  refine tube_of_single (hp.pull r) hi ?_ base
    (by rw [hax]; exact hy.map _) reg
  refine single hη d hd.eq_zero sq ((dvd_pow_self _ hn.ne').trans dvd)
    hi j hax.symm base ?_
  intro U v hv
  rw [← raw_comp b] at hv
  obtain ⟨u,hu⟩ := hq.lift (v ≫ i) (by rw [map_pow,hv,zero_pow hn.ne'])
  rw [← Category.assoc v i, ← hu, Category.assoc, ← hm,
    ← Category.assoc u, ← cl v u hu.symm hv]
  rw [← Category.assoc j,hj,← Category.assoc a,h1,Category.assoc]

end Deformation.Sprout
end OAI.AlgebraicGeometry.FunctionFieldBSD
