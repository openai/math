module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.ED.Diagonal
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Bridge.Certify

/-!
# Actor-caps bridge

Proof of ActorLaws. Build a graded Bridge from a wall, optionally restricting
the test domain if the actor vanishes for functions zero there. Certify
locations additively on this bridge, obtaining all the desired relations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

open Edges Code

variable [Division] [TorsionData] {R : Type} [CommRing R] [Algebra K0 R]

lemma active_zero [TorsionLaws] : Active (Mark.zero R) := by
  refine ⟨Mark.regular_zero,?_⟩
  have hθ : thetaFn 0 = 0 := (TorsionLaws.zero_iff 0).mpr ⟨0,by simp⟩
  have hx := (TorsionLaws.nonvanishing 0).resolve_left (not_ne_iff.mpr hθ)
  refine ⟨0,algebraMap K0 R ((thetaX 0)⁻¹),?_⟩
  rw [zero_mul,zero_add]
  change _ * algebraMap K0 R (thetaX 0) = 1
  rw [← map_mul, inv_mul_cancel₀ hx,map_one]

abbrev Triple (α : Type) := Fin 3 → α

lemma expand [TorsionLaws] [Division.Laws] {d : Triple ℚ} {f} (hf : f ∈ gamma (Width.diag d)) :
    ∃ (ι : Type) (_ : Fintype ι) (A B C : ι → P → K0),
      (∀ i, A i ∈ unary (d 0)) ∧ (∀ i, B i ∈ unary (d 1)) ∧ (∀ i, C i ∈ unary (d 2)) ∧
      f = ∑ i, (fun x => A i (x 0) * (B i (x 1) * C i (x 2))) := by
  refine gamma_diag_induction (motive := fun f => ∃ (ι : Type) (_ : Fintype ι)
    (A B C : ι → P → K0),
    (∀ i, A i ∈ unary (d 0)) ∧ (∀ i, B i ∈ unary (d 1)) ∧ (∀ i, C i ∈ unary (d 2)) ∧
    f = ∑ i, (fun x => A i (x 0) * (B i (x 1) * C i (x 2))))
    1 1 (mul_one _) (mul_one _) d (by simpa) ?_ ?_
  · intro g hg c
    refine ⟨Unit,inferInstance,fun _ => c • g 0, fun _ => g 1, fun _ => g 2,
      fun _ => Submodule.smul_mem _ c (hg _), fun _ => hg _,fun _ => hg _,?_⟩
    ext x
    simp [Fin.prod_univ_three,mul_assoc]
  · rintro _ _ ⟨ι,_,A,B,C,hA,hB,hC,rfl⟩ ⟨κ,_,A',B',C',hA',hB',hC',rfl⟩
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim A A',Sum.elim B B',Sum.elim C C',
      Sum.rec hA hA',Sum.rec hB hB',Sum.rec hC hC', by rw [Fintype.sum_sum_type]; rfl⟩

variable {X : Type} {p : X → Triple P} {w : Wall R}

def Test (w : Wall R) (p : X → Triple P) : Prop :=
  ∀ {d f}, f ∈ gamma (Width.diag d) → (∀ t, f (p t) = 0) → w.actor d f = 0

lemma test_id (w : Wall R) : Test w id :=
  fun {_ f} _ e => by rw [show f = 0 from funext e,map_zero]

lemma test_add [TorsionLaws] [Division.Laws] (h : Sniff w.x w.y w.z) :
    Test w (fun p : P × P => ![p.1,p.2,p.1+p.2]) := by
  intro d f hf e
  obtain ⟨_,_,A,B,C,hA,hB,hC,rfl⟩ := expand hf
  rw [map_sum]
  simp_rw [Wall.actor_apply, ← mul_assoc]
  exact h hA hB hC (fun s t => by simpa [mul_assoc] using e (s,t))

def marker (w : Wall R) : Triple (Mark R) := ![w.x,w.y,w.z]

structure Act (w : Wall R) (p : X → Triple P) : Prop where
  test : Test w p
  x : Active w.x
  y : Active w.y
  z : Active w.z

lemma Act.active (h : Act w p) (i : Fin 3) : Active (marker w i) := by
  fin_cases i
  exact h.x
  exact h.y
  exact h.z

variable [Phases] [ColumnAPI]

def Act.bridge [TorsionLaws] (h : Act w p) : Bridge (Triple ℚ) X R where
  atGrade d g a := ∃ f ∈ gamma (Width.diag d), g = f ∘ p ∧ a = w.actor d f
  zero _ := ⟨0,zero_mem _,rfl, (map_zero _).symm⟩
  const c := by
    refine ⟨c • 1, Submodule.smul_mem _ _ (by simpa using gamma_one), ?_, ?_⟩
    · ext; simp
    · rw [map_smul,w.actor_one h.x.regular h.y.regular h.z.regular,Algebra.smul_def,mul_one]
  add := by
    rintro _ _ _ _ _ ⟨_,hf,rfl,rfl⟩ ⟨_,hg,rfl,rfl⟩
    exact ⟨_,add_mem hf hg,rfl,(map_add ..).symm⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨f,hf,rfl,rfl⟩ ⟨g,hg,rfl,rfl⟩
    exact ⟨f*g,by simpa using gamma_mul hf hg,rfl,
      (ColumnAPI.actor_mul _ h.x.regular h.y.regular h.z.regular hf hg).symm⟩
  detects := by
    rintro _ _ ⟨_,hf,e,rfl⟩
    exact h.test hf (congrFun e.symm)

lemma Act.single [TorsionLaws] (h : Act w p) (i : Fin 3) {d f} (hf : f ∈ unary d) :
    h.bridge (Pi.single i d) (fun t => f (p t i)) ((marker w i).eval d f) := by
  let g j := if j = i then f else 1
  have hg j : g j ∈ unary ((Pi.single i d : Triple ℚ) j) := by
    by_cases e : j = i
    · simpa [e,g]
    · simpa [e,g] using unary_one
  refine ⟨_, gamma_diag _ hg, ?_, ?_⟩
  · ext
    fin_cases i <;> simp [Fin.prod_univ_three,g]
  · simp only [Fin.prod_univ_three,mul_assoc,Wall.actor_apply]
    fin_cases i <;> simp [g,marker,h.x.regular.one,h.y.regular.one,h.z.regular.one]

variable [Quartic] [UnaryLaws] [QuarticLaws]

omit [ColumnAPI] in
lemma coords_basis :
    ∃ b : Module.Basis Vec K0 (code 4 0), ∀ i, (b i).val = fun p => coords p i := by
  rw [UnaryLaws.code_no_twist]
  obtain ⟨b,h⟩ := QuarticLaws.basis
  exact ⟨b, fun i => funext fun p => (h p i).symm⟩

lemma shift_mem (a i) : shift a i ∈ unary 4 := by
  obtain ⟨b,h⟩ := coords_basis
  exact ColumnAPI.unary_shift4 a _ (h i ▸ (b i).property)

lemma pair (x : Mark R) (hx : x.Regular) (a : P) (D : AddSubgroup R) (s t : R)
    (row : s * x.eval 2 (Edges.col false) + t * x.eval 2 (Edges.col true) = 1)
    (cost : ∀ i j : ℕ, i+j = 5 → ∀ g ∈ unary 6, s^i * t^j * x.eval 6 g ∈ D) :
    ∃ r : Vec → R, (∀ i, r i ∈ D) ∧ column x a ⬝ᵥ r = 1 := by
  obtain ⟨b,h⟩ := coords_basis
  obtain ⟨r,hD,e⟩ := ColumnAPI.pair x hx b a D s t row cost
  simp only [h] at e
  exact ⟨r,hD,by rw [dotProduct_comm]; exact e⟩

lemma projector {x : Mark R} (hx : Active x) (a : P) :
    ∃ Q, Projects Q (column x a) := by
  obtain ⟨s,t,e⟩ := hx.pair
  obtain ⟨r,_,hr⟩ := pair x hx.regular a ⊤ s t e (fun _ _ _ _ _ => trivial)
  exact ⟨_,r,hr,rfl⟩

variable [TorsionLaws]

lemma Act.certQ (h : Act w p) (i) (a) {Q}
    (hp : Projects Q (column (marker w i) a)) :
    h.bridge.CertQ (fun t => p t i + a) Q :=
  Bridge.certQ_coord _ _ (v := fun t k => shift a k (p t i))
    (fun t => ⟨(phase a (p t i)^4)⁻¹, funext fun _ => div_eq_inv_mul ..⟩)
    (fun k => h.single i (shift_mem a k)) hp

variable [Package]

lemma Act.cert (h : Act w p) (i) :
    h.bridge.Cert (fun t => p t i) (loc (marker w i)) := by
  obtain ⟨Q,hQ⟩ := projector (h.active i) 0
  obtain ⟨l,c,_⟩ := Bridge.CertQ.line (h.certQ i 0 hQ)
  obtain ⟨Q',hQ',c'⟩ : ∃ Q, Projects Q (column (marker w i) 0) ∧ Caps Q (loc (marker w i)) :=
    Classical.epsilon_spec (p := fun l => ∃ Q, Projects Q (column (marker w i) 0) ∧ Caps Q l)
      ⟨_,Q,hQ,c⟩
  exact ⟨Q',c',fun e => by simpa using h.certQ i 0 hQ' e⟩

lemma caps (x : Mark R) (hx : Active x) (a Q) :
    Caps Q (loc x + tor R (red a)) ↔ Projects Q (column x a) := by
  have h : Act (Wall.mk x x x) id := ⟨test_id _,hx,hx,hx⟩
  obtain ⟨Q',hQ'⟩ := projector hx a
  obtain ⟨l,c,hl⟩ := Bridge.CertQ.line (h.certQ 0 a hQ')
  have e : l = loc x + tor R (red a) := hl.eq ((h.cert 0).add (h.bridge.cert_tor a)) (fun _ => rfl)
  rw [← e, caps_iff c, hQ'.iff]

lemma loc_zero : loc (Mark.zero R) = 0 := by
  obtain ⟨Q,c⟩ := exists_caps (loc (Mark.zero R) + tor R (red 0))
  have h := (caps _ active_zero 0 Q).mp c
  have c' : Caps Q (tor R (red 0)) := by
    rw [tor_iff]
    apply Projects.of_smul (c := algebraMap K0 R ((phase 0 0^4)⁻¹))
    convert h using 1
    ext i
    simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul, ← map_mul]
    change _ = algebraMap K0 R (shift 0 i 0)
    rw [shift,shift4,add_zero,div_eq_inv_mul]
  simpa using c.unique c'

lemma add [Division.Laws] {x y z : Mark R}
    (hx : Active x) (hy : Active y) (hz : Active z) (hs : Sniff x y z) :
    loc z = loc x + loc y := by
  have h : Act (Wall.mk x y z) _ := ⟨test_add hs,hx,hy,hz⟩
  exact (h.cert 2).eq ((h.cert 0).add (h.cert 1)) (fun _ => rfl)

lemma rel (w : Wall R) (hx : Active w.x) (hy : Active w.y) (hz : Active w.z)
    {a : P} {Q} (hq : Caps Q (loc w.x + loc w.y + loc w.z + tor R (red a))) (i j k) :
    w.Rel 4 (shift a i) (shift a j) (Q i k) (Q j k) := by
  have h : Act w id := ⟨test_id _,hx,hy,hz⟩
  have ht := (((h.cert 0).add (h.cert 1)).add (h.cert 2)).add (h.bridge.cert_tor a)
  intro d c hc
  let v i := Wall.along (shift a i) * c
  rw [mul_comm _ (Q i k), mul_comm _ (Q j k)]
  refine ht.column hq (w := d) (v := fun t i => v i t) ?_
    (a := fun i => w.actor d (v i)) (fun i => ⟨_,?_,rfl,rfl⟩) i j k
  · intro t
    use c t * (phase a (t 0 + t 1 + t 2)^4)⁻¹
    ext i
    simp only [v,Pi.mul_apply,Wall.along,shift,shift4,Pi.smul_apply,id,smul_eq_mul,
      div_eq_inv_mul]
    ring
  · have hv : Wall.along (shift a i) ∈ gamma (Wall.sumWidth 4) := by
      simpa [Wall.along, Wall.sumWidth,dotProduct,Fin.sum_univ_three] using!
        gamma_of_unary (shift_mem a i) (1 : Triple P)
    simpa using gamma_mul hv hc

public theorem actorLaws [Division.Laws] : ActorLaws where
  coords_basis := coords_basis
  shift_mem := shift_mem
  active_zero _ := active_zero
  loc_zero _ := loc_zero
  caps := caps _
  add := add
  rel := rel
  pair := pair

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
