module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Leaf
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Stage
import OAI.NumberTheory.HeckeWeil.Money

/-! Realizing the transcript as a winning scene with packet weight. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Set
open scoped BigOperators

variable [FlagTheory.{1}] {g n k : ℕ} {j : Scale g} {L R : Type 1}
  [RankLat L] [RankLat R] {C : Type}

namespace Leaf

variable (r : Leaf L g n k C)
  (S : Stage L R n k j) (D : Decoder L (Factor g n))

def index (m : Offset g n) : All g n := (r.lab, r.bin, m)

def packet : Packet g n (Keys L (Factor g n)) C where
  z := S.z
  score m := (sd n j)⁻¹ • D.score (S.f r.lab r.bin m)
  bin := r.bin
  marker b := (r.marker b).value
  time := r.time
  route d := ⟨r.info d, fun q => beta n k j • (r.probe d q).value⟩

def scene [Fintype C] : Scene (Keys L (Factor g n)) (All g n) where
  keys := D.keys
  event := (r.packet S D).win k
  uses := range r.index
  read m := D.score (S.target m)

lemma score_hit (ω) (m) :
    tz g n (r.packet S D).z ≤ (r.packet S D).score m ω ↔
      high n j S.z ≤ D.score (S.f r.lab r.bin m) ω :=
  le_inv_mul_iff₀ (sd_pos S.pos _)

namespace Ready
variable {r D S} (h : r.Ready j S.f D)
include h

lemma scene_win [Fintype C] : (r.scene S D).Win S.tape.lift S.aim (high n j S.z) where
  extend := D.extend S.tape S.input.gauss.two
  meas := (r.packet S D).win_meas _
    (fun m => measurable_const.mul (D.meas (h.target m)))
    (fun b => (h.markers b).marked.meas)
    (fun d q hq => measurable_const.mul (h.probes d q hq).marked.meas)
  sees := by
    rintro _ ⟨m, rfl⟩
    exact D.meas (h.target m)
  win ω he := by
    obtain ⟨m, hm⟩ := (r.packet S D).win_hit he
    exact ⟨r.index m, ⟨m, rfl⟩, (r.score_hit S D ω m).mp hm⟩
  decode := by
    rintro _ ⟨m, rfl⟩ W hw key
    exact D.decode W hw (h.target m) key

section
variable (W : Plane S.tape.lift) (hw : D.keys ⊆ W.keys)
include hw

lemma hit_mass :
    W.P.real (r.packet S D).hit = S.price := by
  have e : (r.packet S D).hit =
      {ω | ∃ m, high n j S.z ≤ D.score (S.f r.lab r.bin m) ω} := by
    ext ω
    exact exists_congr (r.score_hit S D ω)
  obtain ⟨_, f, hf⟩ := S.input.compat r.lab r.bin
  rw [e, ← S.input.bin r.lab r.bin]
  exact (S.input.gauss.hit_eq f hf (fun _ => high n j S.z) W.toModel _
    (fun m m' => D.scores W hw (h.target m) (h.target m'))).symm

lemma beacon : (r.packet S D).toBeacon.Law W.toModel k S.price where
  env := S.env.toEnv
  threshold := S.z_le
  score m := by
    simp only [packet]
    rw [Model.c_smul_left, Model.c_smul_right, D.scores W hw (h.target m) (h.target m),
      pair_self, S.input.norm]
    have := sd_pos S.pos j
    field_simp
  marker b := by
    simp only [packet]
    rw [(h.markers b).var W hw, Fintype.card_fin]
    exact (h.marker b).2
  high b yes m := by
    simp only [packet]
    rw [Model.c_smul_right]
    have c := (h.markers b).solid W hw (h.target m) (h.lit b yes m)
    rw [Fintype.card_fin] at c
    money only [c, (h.marker b).1, S.env.sd_hi, sd_pos S.pos j, S.env.rich]
  low b no m := by
    simp only [packet]
    rw [Model.c_smul_right, (h.markers b).dark W hw (h.target m) (h.dim b no m), mul_zero]
  mass := h.hit_mass W hw
  lower := S.input.lower

lemma apart_cov {d e} {q p} (hq : q ∈ r.steps d) (hp : p ∈ r.steps e)
    (ne : d ≠ e ∨ q ≠ p) :
    W.c (((r.packet S D).route d).step q) (((r.packet S D).route e).step p) = 0 := by
  simp only [packet]
  rw [Model.c_smul_left, Model.c_smul_right,
    (h.probes d q hq).cov_zero W hw (h.probes e p hp) (h.apart d e q hq p hp ne),
    mul_zero, mul_zero]

lemma coins (d) :
    ((r.packet S D).route d).Coins W.toModel (span r.time d) := by
  intro q hq p hp
  split
  · next eq =>
      subst p
      simp only [packet]
      rw [Model.c_smul_left, Model.c_smul_right, (h.probes d q hq).var W hw,
        Fintype.card_fin, dt, ← h.power d q hq]
      ring
  · next ne => exact h.apart_cov W hw hq hp (.inr ne)

lemma signal (i) :
    ((r.packet S D).route (.inl i)).Signal W.toModel k (r.packet S D).toBeacon where
  trial := h.trial (.inl i)
  coins := h.coins W hw (.inl i)
  same q hq m m' := by
    simp only [packet]
    rw [Model.c_smul_left, Model.c_smul_right, Model.c_smul_left, Model.c_smul_right,
      (h.probes (.inl i) q hq).same W hw (h.target m) (h.target m') (h.same i q hq m m')]
  lower q hq m := by
    simp only [packet]
    have c := (h.probes (.inl i) q hq).solid W hw (h.target m) (h.yes i q hq m)
    rw [Fintype.card_fin] at c
    rw [Model.c_smul_left, Model.c_smul_right, dt, ← h.power (.inl i) q hq, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans_eq (by unfold beta; ring)

lemma packet : (r.packet S D).Law W.toModel k S.price where
  toLaw := h.beacon W hw
  trial d := h.trial d
  coins := h.coins W hw
  apart := fun ne _ hq _ hp => h.apart_cov W hw hp hq (.inl ne)
  words d b q hq := by
    simp only [Leaf.packet]
    rw [Model.c_smul_left, (h.probes d q hq).cov_zero W hw (h.markers b)
      (h.separate d q hq b), mul_zero]
  noise c m q hq := by
    simp only [Leaf.packet]
    rw [Model.c_smul_left, Model.c_smul_right,
      (h.probes (.inr c) q hq).dark W hw (h.target m) (h.no c q hq m), mul_zero, mul_zero]
  signal := h.signal W hw

end

lemma weight [Fintype C] :
    (r.scene S D).Weight S.tape.lift (r.charge S.price) :=
  fun W hw => (h.packet W hw).weight

lemma cap [Fintype C] {v} (le : v ≤ S.f₁ ⊔ S.f₂) :
    (r.scene S D).Cap S.tape.lift (fun _ => v) (mass n j) (S.b - r.earn j S.rent) := by
  rintro W hw key _ ⟨m, rfl⟩
  change W.c (D.score (S.f r.lab r.bin m)) _ ≤ _
  rw [D.cov W hw (h.target m) key]
  have bound i := (D.tracks i).tax_bound S.pos (h.target m) (S.input.avg ..)
    (h.inj i) (h.cells i) (fun x => h.solid i x m) le S.cap.2
  refine (Finset.expect_le_expect (fun i _ => bound i)).trans_eq ?_
  rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const]
  rfl

lemma earn_nonneg : 0 ≤ r.earn j S.rent :=
  Finset.expect_nonneg (fun i _ => S.pays.tax_nonneg S.pos
    (fun x => (D.tracks i).step (h.cells i x)))

lemma earn_le : r.earn j S.rent ≤ S.b - S.a := by
  let m : Offset g n := ⟨0, S.grid_pos⟩
  unfold earn
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  exact S.pays.tax_le S.pos (fun x => (D.tracks i).step (h.cells i x))
    (((D.tracks i).captured (h.target m) (h.inj i) (h.cells i) (credit_mem g)
      (fun x => h.solid i x m)).trans_eq (S.input.avg ..))

end Ready

variable {r}

lemma Good.earn_nonneg (h : r.Good j S.f) : 0 ≤ r.earn j S.rent :=
  h.choose_spec.earn_nonneg (S := S)

lemma Good.earn_le (h : r.Good j S.f) : r.earn j S.rent ≤ S.b - S.a :=
  h.choose_spec.earn_le (S := S)

end Leaf
end OAI.NumberTheory.BSD.RADCOM.Find.Search
