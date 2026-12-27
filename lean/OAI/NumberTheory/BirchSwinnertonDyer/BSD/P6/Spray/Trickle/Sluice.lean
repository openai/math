module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Collect

/-! # Naturality and transfers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false
open AlgebraicGeometry _root_.Topology Topology Modular.Geo Hodge Function
variable {p : Nat.Primes}

local notation "C" => Cp p
local notation "D" => Disk p
local notation "ι" => algebraMap C D

open Sing

variable {k : Type} [Field k] {B : Vista k} {X Y : QP k}
  {i : k →+* Cp p}

def Stack.pull {b : k →+* ℂ} (a : Stack p b Y) (f : X ⟶ Y) : Stack p b X :=
  fun n => f.B _ _ (a n)

lemma Flows.pull {b : k →+* ℂ} {a : Stack p b Y} (ha : Flows a) (f : X ⟶ Y) :
    Flows (a.pull f) := by
  intro n
  rw [Stack.pull,Stack.pull]
  rw [← ha n]; exact (bPull_bCoeff ..).symm

namespace Intake
variable (s : Intake B i)

lemma tap_pull (d : X.Dim 1) (e : Y.Dim 1) (f : X ⟶ Y)
    {a : Stack p B.emb Y} (ha : Flows a)
    {x : X.space.pt i} {y : Y.space.pt i} (h : f.hom.app i x = y)
    (v : X.space.Tangent x) :
    s.tap (a.pull f) x v = s.tap a y (f.hom.tangentTo h v) := by
  have : SmoothOfRelativeDimension 1 X.space.scheme.hom := d
  obtain ⟨γ,hγ,c,rfl⟩ := speed_all x v
  rw [map_smul,map_smul,map_smul,← speed_app]
  choose u hu using fun n => s.bend.has (f.hom.app _ γ) (a n)
  exact congrArg _ (tendsto_nhds_unique
    (s.tap_tendsto d (ha.pull f) γ hγ u (fun n => (hu n).pull))
    (s.tap_tendsto e ha _ _ u hu))

abbrev foam : C →+* ℂ := s.ρ.comp ι

lemma foam_over : s.foam.comp i = B.emb := s.over

abbrev mark : Y.space.pt i → B.pt Y :=
  Y.space.map _ s.foam_over

abbrev base : D →+* ℂ :=
  s.foam.comp (pearl 0).toRingHom

lemma base_comp : s.base.comp ι = s.ρ.comp ι :=
  RingHom.ext fun z => congrArg s.foam ((pearl 0).commutes z)

lemma baseSocket : Socket B (nozzle i) s.base :=
  Socket.of_closed i ι rfl (by rw [nozzle, ← RingHom.comp_assoc,s.base_comp]; exact s.over)

lemma base_eq (γ : Y.space.pt (nozzle i)) :
    s.baseSocket.spot γ = s.mark (bead γ 0) :=
  (Y.space.map_map _ _ _ _ γ).symm

lemma joined_base (γ : Y.space.pt (nozzle i)) :
    Joined (s.baseSocket.spot γ) (s.socket.spot γ) :=
  (s.socket.joined s.inj i ι rfl s.baseSocket s.base_comp γ).symm

variable {f : X ⟶ Y} {J : Type} [Fintype J]

lemma note_tr (hf : f.IsEtCover)
    {a : Stack p B.emb X} (ha : Flows a) {b : Stack p B.emb Y} (hb : Flows b)
    (tr : ∀ n, (hf.top B.emb).bTransfer _ (a n) = b n)
    (γ : Y.space.pt (nozzle i)) (δ : J → X.space.pt (nozzle i))
    (e : ∀ j, f.hom.app _ (δ j) = γ)
    (l : Vet.Labels B f (s.mark (bead γ 0)) (fun j => s.mark (bead (δ j) 0))) :
    s.note b γ = ∑ j, s.note a (δ j) := by
  have labels := s.socket.labels s.inj hf s.baseSocket (s.joined_base γ) e
    (by simpa only [base_eq])
  choose u hu using fun n j => s.bend.has (δ j) (a n)
  apply tendsto_nhds_unique (s.bend.tendsto hb (fun n => ∏ j, u n j)
    (fun n => tr n ▸ s.socket.key_transfer hf δ labels _ _ (hu n)))
  refine (tendsto_finsetSum _ (fun j _ => s.bend.tendsto ha _ (fun n => hu n j))).congr ?_
  simp [Bend.sipVal]

lemma et_tangent (g : X ⟶ Y) [Etale g.hom.scheme.left]
    {x : X.space.pt i} {y : Y.space.pt i} (e : g.hom.app i x = y) :
    Bijective (g.hom.tangentTo e) := by subst y; exact g.hom.bijective_tangent x

lemma tap_tr (dx : X.Dim 1) (dy : Y.Dim 1) (hf : f.IsEtCover)
    {a : Stack p B.emb X} (ha : Flows a) {b : Stack p B.emb Y} (hb : Flows b)
    (tr : ∀ n, (hf.top B.emb).bTransfer _ (a n) = b n)
    (y : Y.space.pt i) (x : J → X.space.pt i)
    (e : ∀ j, f.hom.app _ (x j) = y)
    (l : Vet.Labels B f (s.mark y) (fun j => s.mark (x j)))
    (v : Y.space.Tangent y) (w : ∀ j, X.space.Tangent (x j))
    (hw : ∀ j, f.hom.tangentTo (e j) (w j) = v) :
    s.tap b y v = ∑ j, s.tap a (x j) (w j) := by
  have : SmoothOfRelativeDimension 1 Y.space.scheme.hom := dy
  have := hf.etale
  obtain ⟨γ,hγ⟩ := exists_spring y
  obtain ⟨σ,hσ,nσ,h⟩ := exists_hold
    ((eventually_all.mpr fun j => exists_shift_lift f.hom _ (f.hom.bijective_tangent _) γ
      ((e j).trans hγ.zero.symm)).mono fun _ h σ hσ j => h j σ hσ)
  choose δ hd he using h
  have z := (hσ.zero γ).trans hγ.zero
  obtain ⟨c,rfl⟩ := speed_span z (by rw [hσ.speed_eq hγ.zero]; exact smul_ne_zero nσ hγ.ne) v
  have tr := s.note_tr hf ha hb tr _ δ he (by simpa only [z,hd])
  rw [map_smul, s.tapped dy hb, tr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : c • speed (δ j) (hd j) = w j := by
    apply (et_tangent f (e j)).1
    rw [map_smul, ← speed_app, hw]
    exact congrArg _ (speed_congr (he j) _ _)
  rw [← eq, map_smul,s.tapped dx ha]

end Intake

lemma flows_zero {b : k →+* ℂ} : Flows (0 : Stack p b Y) :=
  fun _ => map_zero _

lemma Flows.add {b : k →+* ℂ} {a a' : Stack p b Y} (h : Flows a) (h' : Flows a') :
    Flows (a+a') :=
  fun n => (map_add _ _ _).trans (congrArg₂ _ (h n) (h' n))

namespace Intake
variable (s : Intake B i) {a b : Stack p B.emb Y}

lemma tap_add (d : Y.Dim 1) (ha : Flows a) (hb : Flows b) (x : Y.space.pt i) :
    s.tap (a+b) x = s.tap a x + s.tap b x := by
  have : SmoothOfRelativeDimension 1 Y.space.scheme.hom := d
  refine LinearMap.ext fun v => ?_
  obtain ⟨γ,hγ,c,rfl⟩ := speed_all x v
  rw [map_smul,map_smul, LinearMap.add_apply]
  congr 1
  rw [s.tapped d (ha.add hb), s.tapped d ha, s.tapped d hb]
  apply tendsto_nhds_unique (s.bend.tendsto (ha.add hb) _
    (fun n => (s.bend.key_pick γ (a n)).mul (s.bend.key_pick γ (b n))))
  simpa [Bend.sipVal] using (s.bend.tendsto_pick γ ha).add (s.bend.tendsto_pick γ hb)

lemma tap_zero (d : Y.Dim 1) (x : Y.space.pt i) :
    s.tap 0 x = 0 := by
  simpa using s.tap_add d flows_zero flows_zero x

variable {l : Type} [Field l] {E : Vista l} {j : l →+* Cp p}

def before (r : Intake E j) (t : E.Step k) : Intake t.src (j.comp t.map) :=
  ⟨r.ρ,r.inj,(congrArg (·.comp t.map) r.over)⟩

lemma tap_bc (r : Intake E j) (t : E.Step k) (d : Y.Dim 1)
    {a : Stack p t.src.emb Y} (ha : Flows a)
    (x : Y.space.pt (j.comp t.map)) (v : Y.space.Tangent x) :
    (r.before t).tap a x v = r.tap (Y := Y.bc t.map) a x v := by
  have : SmoothOfRelativeDimension 1 Y.space.scheme.hom := d
  obtain ⟨γ,hγ,c,rfl⟩ := speed_all x v
  let g : Module.Dual C (Y.space.Tangent x) := r.tap (Y := Y.bc t.map) a x
  change _ = g _
  rw [map_smul,map_smul]
  choose u hu using fun n => (r.before t).bend.has γ (a n)
  refine congrArg _ (tendsto_nhds_unique ((r.before t).tap_tendsto d ha γ hγ u hu)
    (r.tap_tendsto (d.bc t.map) (a := a) ha (x := x) γ hγ u ?_))
  exact fun n => Socket.key_bc (Y := Y) t r.socket (r.before t).socket γ (a n) (hu n)

end Intake

variable {b : k →+* ℂ}

def Stack.cup (a m : Stack p b Y) : Stack p b Y :=
  fun n => bCup _ _ (a n) (m n)

lemma Flows.cup {a m : Stack p b Y} (ha : Flows a) (hm : Flows m) :
    Flows (a.cup m) := by
  intro n
  rw [Stack.cup,bCoeff_bCup,ha n,hm n]
  rfl

def Level (a : Stack p b Y) (d : ℤ) : Prop :=
  ∀ n, (Y.B ..).Deg d (a n)

/-- Degree-zero classes reducing a given weight function. -/
structure Dye (m : Stack p b Y) (w : Y.space.pt b → ℤ_[p]) : Prop where
  zero : Level m 0
  val (n : ℕ) (x) : bAtPt x (m n) = PadicInt.toZModPow n (w x)

lemma Dye.flows {m : Stack p b Y} {w} (h : Dye m w) : Flows m := by
  intro n
  apply bAtPt_ext ((bCoeff ..).graded (h.zero _)) (h.zero _)
  intro x
  rw [bAtPt_bCoeff, h.val, h.val]
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n _ (Nat.le_succ n)) _

lemma Level.cup {a m : Stack p b Y} (ha : Level a 1) (hm : Level m 0) :
    Level (a.cup m) 1 :=
  fun n => (bCup ..).deg (ha n) (hm n)

private lemma tends_cast (z : ℤ_[p]) :
    Tendsto (fun n => ((PadicInt.toZModPow n z).val : C))
      atTop (𝓝 (algebraMap ℚ_[p] C z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (Bend.rad_zero p)
  let m := (PadicInt.toZModPow n z).val
  have h : ((m : ℤ_[p]) - z) ∈ RingHom.ker (PadicInt.toZModPow n) :=
    RingHom.mem_ker.mpr (by simp [m])
  rw [PadicInt.ker_toZModPow] at h
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp h
  have eq : (m : C) - algebraMap ℚ_[p] C z = (p.val : C)^n * algebraMap ℚ_[p] C y := by
    simpa using congrArg (fun x : ℤ_[p] => algebraMap ℚ_[p] C x) hy
  rw [dist_eq_norm,eq,norm_mul,norm_algebraMap',norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) y.property

lemma Intake.tap_cup (s : Intake B i) (d : Y.Dim 1)
    {a m : Stack p B.emb Y} {w} (ha : Flows a) (h : Dye m w)
    (x : Y.space.pt i) (v : Y.space.Tangent x) :
    s.tap (a.cup m) x v = algebraMap ℚ_[p] C (w (s.mark x)) * s.tap a x v := by
  have : SmoothOfRelativeDimension 1 Y.space.scheme.hom := d
  obtain ⟨γ,hγ,c,rfl⟩ := speed_all x v
  rw [map_smul,map_smul,mul_smul_comm,s.tapped d (ha.cup h.flows),s.tapped d ha]
  congr 1
  apply tendsto_nhds_unique
    (s.bend.tendsto (ha.cup h.flows) _ (fun n => (s.bend.key_pick γ (a n)).cup (h.zero n)))
  have hy : Joined (s.mark x) (s.socket.spot γ) := by
    simpa only [s.base_eq,hγ] using s.joined_base γ
  refine ((tends_cast _).mul (s.bend.tendsto_pick γ ha)).congr fun n => ?_
  erw [← bAtPt_eq hy (m n),h.val]
  simp only [Bend.sipVal, map_pow, toAdd_pow, nsmul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
