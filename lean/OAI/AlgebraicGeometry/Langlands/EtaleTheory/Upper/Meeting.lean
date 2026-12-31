module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Rows
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Appointment
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inflate

/-! The moment estimate for adic systems on a curve. -/

set_option autoImplicit false

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
open CategoryTheory NumberTheory.Langlands.AG Space Site Function

variable {s : Disk} {ℓ : ℕ} [Fact ℓ.Prime]


private lemma generate {X : Spc} {W A B : Adic ℓ etale X}
    (m : W.Pair A B) (w : W.Good) (a : A.Good) (p : etale.Pt X)
    (h : Module.finrank ℚ_[ℓ] (W.pt p).Q = 1)
    (s : (m.tensorLift.pt p).Surjective) :
    ∃ x, Surjective ((m.pt p).Q x) := by
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp h
  refine ⟨b (), fun y => ?_⟩
  obtain ⟨z,rfl⟩ := s.Q ((w.tensor a).finite _) y
  obtain ⟨z,rfl⟩ := (w.tensor_Q a p).2 z
  induction z with
  | add _ _ g k =>
    obtain ⟨x,e⟩ := g
    obtain ⟨y,f⟩ := k
    exact ⟨x+y, by simp only [map_add,e,f]⟩
  | tmul x y =>
    have eq := (m.tensorLift_tmul.pt p).Q x y
    have id (D : Adic ℓ etale X) : (D.id.pt p).Q = LinearMap.id :=
      Tower.id_Q
    rw [id,id,LinearMap.id_apply,LinearMap.id_apply] at eq
    rw [TensorProduct.lift.tmul,eq]
    have hx : (b.repr x ()) • b () = x := by simpa using b.sum_repr x
    refine ⟨(b.repr x ()) • y, ?_⟩
    rw [map_smul, ← LinearMap.smul_apply, ← map_smul,hx]

variable [Inputs] {D : Spc} {j : D ⟶ s.line} {p : etale.Pt D}

private lemma rational (inv : InvertibleOn s.base ℓ)
    (path : etale.PathBase D) (hj : OpenImm j)
    (sub : Set.range (ptMap j) ⊆ s.chart) (o : Orbit s j p) :
    Scene.Rational.{_,1} o.scene ((s.p:ℚ_[ℓ]) ^ s.d) := by
  intro X cont
  have emb := embedded hj.immersion
  obtain ⟨B,l,sound,e,r⟩ := Adic.realize path X.ρ cont
  let A := B.extend emb
  have E := B.extension emb
  have a := E.good hj.immersion (l.good sound)
  have l' := l.byIso E.iso.symm
  have t : Strip A (Set.range (ptMap j)) :=
    ⟨hj.isOpen, sub, clear hj l', held E.support⟩
  obtain ⟨f,hf⟩ := E.iso
  let e' := (LinearEquiv.ofBijective _ (hf.pt p).Q).trans e
  obtain ⟨c⟩ := UniversalCycle.get inv
  obtain ⟨x,hx⟩ := generate (Wind.gust A c) (Wind.good _) a (p.map j)
    (Wind.one _ _) (fun n => Wind.gust_onto A c hj l' n p)
  obtain ⟨b⟩ := (etale.pathBase s.base).journey (p.map (j ≫ s.proj)) (geoPt s.x)
  refine Appointment.certificate ?_ path emb b o (mt (fun h => sub h) s.infy_not)
  refine ⟨A,E.support,l',Wind.inherit_sound (hf.pt p) (sound _),
    e'.symm,?_,fun i => (a.row inv i).fg _, ?_, ?_, ?_, _,c,x,hx⟩
  · intro g y
    obtain ⟨z,rfl⟩ := e'.surjective y
    change e'.symm _ = (l'.rep p g) (e'.symm (e' z))
    rw [e'.symm_apply_apply]
    apply e'.injective
    rw [e'.apply_symm_apply]
    change X.ρ g (e ((f.pt p).Q z)) = e ((f.pt p).Q (l'.rep p g z))
    rw [← r]
    exact congrArg e (l'.natural_Q l _ f z)
  · apply Tower.subsingleton_Q; exact fun n => t.zero inv n _
  · exact (a.row inv 2).stratified.field (𝟙 s.base)
  · exact fun g n => formula inv _ (s.dpos n) a g

variable {ι : ℚ_[ℓ] →+* ℂ} {A B : Adic ℓ etale s.line}

omit [Inputs] in
private lemma real (o : Orbit s j p) (a : A.Good) (l : (A.pull j).Lisse) :
    o.Realizes ι (leaf ι A) := by
  refine ⟨_,l,(a.pull _).fg _, fun n u h => ?_⟩
  refine Eq.symm ((color_pull ι A j _).trans ?_)
  exact color_congr ι A _ (s.z_fixed u) (o.fac _ h)

/-- The moment estimate on a dense open of P¹:
a mean-square bound implies a sharp spectral bound (given trace-real envelope). -/
public lemma meeting (inv : InvertibleOn s.base ℓ) (a : A.Good) (b : B.Good)
    {R : ℝ} (hR : 0 ≤ R) {S : Set s.Ω} (sparse : S ∈ Filter.cofinite)
    (r : (leaf ι A).RealPair (leaf ι B) S) (m : (leaf ι A).Mean S R) :
    ∃ U, Window s U ∧ ClearOn A U ∧ (leaf ι A).Bound (s.values U) R := by
  obtain ⟨_,v,l⟩ := window a
  obtain ⟨_,w,l'⟩ := window b
  obtain ⟨U,u,k,t⟩ := (v.inter w).avoid sparse
  have la := l.mono (k.trans Set.inter_subset_left)
  have lb := l'.mono (k.trans Set.inter_subset_right)
  refine ⟨_,u,la,?_⟩
  have := u.path.conn
  have j := gate_open u.opens
  have := j.mono
  obtain ⟨o⟩ := Orbit.obtain_orbit (p := Classical.ofNonempty) u.path j.immersion
  have q := rational inv u.path j ((range_gate _).subset.trans u.sub) o
  have z := Orbit.improve q (real o a la.gate) (real o b lb.gate) hR r m
    (fun n x e => t n x ((range_gate _).subset e))
  rwa [range_gate] at z

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
