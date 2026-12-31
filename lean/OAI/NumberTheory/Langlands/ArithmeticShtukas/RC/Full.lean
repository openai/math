module

public import OAI.NumberTheory.Langlands.RCStage
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic

/-!
# Detecting stages

Slots here (`I`, `M`, `K`, `L`) have a scaling, subquotient-dense
wire. Assume transverse compression. Full stages, i.e. generated
on cuts, suffice for probe detection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Filter WireSys

variable {N K : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  [Tensor K] [Abel K] [Measured K]
  {k : TFun N K}

structure Slot (k : TFun N K) : Prop where
  dense : k.SubquotDense
  scales : k.Scales 1
  compress : k.Compresses (len N)

namespace Slot

variable [TensorMeasured K]

theorem cofinal (h : Slot k) : k.ArrowCofinal :=
  h.compress.arrowCofinal h.dense h.scales

omit [TensorMeasured K] in
theorem all (h : Slot k) : AllLengths K where
  exists_len r hr := by
    obtain ⟨X,hx⟩ := h.compress.all_sizes r hr
    exact ⟨k X,(h.scales.len_eq X).trans hx⟩

theorem obj (h : Slot k) (X Y : K) :
    ∃ (a : K) (x y : N), 0 < len K a ∧
      Nonempty (IsoA (X ⊗ₒ a) (k x)) ∧ Nonempty (IsoA (Y ⊗ₒ a) (k y)) := by
  have := h.compress.neBot
  obtain ⟨b,hb,⟨x,hx⟩,⟨y,hy⟩⟩ :=
    ((batteryFilter.mass _).and ((h.compress.iso_some (h.dense X)).and
      (h.compress.iso_some (h.dense Y)))).exists
  exact ⟨_,_,_,by rw [h.scales.len_eq,hb]; exact zero_lt_one,hx,hy⟩

theorem mass (h : Slot k) (X : N) : k.wireSys.mass X = len N X :=
  (mass_ofCategory K (k X)).trans (h.scales.len_eq _)

theorem eventually_fits (h : Slot k)
    {X : N} (hx : 0 < len N X) : ∀ᶠ b in batteryFilter (len N), FitsIn X b := by
  obtain ⟨Y,hy⟩ := h.compress.all_sizes _ (inv_pos_of_pos hx).le
  have ht : len N (X ⊗ₒ Y) = 1 := by rw [h.compress.mass_mul,hy,mul_inv_cancel₀ hx.ne']
  exact (batteryFilter.fits ht).mono fun _ => (FitsIn.left ..).trans

theorem eventually_covers (h : Slot k) {U : K} (hu : 0 < len K U) :
    ∀ᶠ b in batteryFilter (len N), FitsIn U (k b) := by
  obtain ⟨a,x,_,ha,⟨e⟩,_⟩ := h.obj U U
  have hx : 0 < len N x := by
    rw [← h.scales.len_eq, ← (len K).iso e,len_tObj]
    exact mul_pos hu ha
  exact (h.eventually_fits hx).mono fun _ hb =>
    FitsIn.trans ⟨a,⟨e⟩⟩ (hb.map k)

theorem stock (h : Slot k) (c : CountableInterFilter (batteryFilter (len N))) :
    Stock k.wireSys := by
  have := h.compress.neBot
  intro ι _ X hx
  simp_rw [h.mass] at hx ⊢
  exact ((batteryFilter.mass _).and (eventually_countable_forall.mpr fun i =>
    h.eventually_fits (hx i))).exists

theorem inter (h : Slot k) (c : CountableInterFilter (batteryFilter (len N))) :
    CountableInterFilter (batteryFilter (len K)) := by
  have := h.compress.neBot
  apply batteryFilter.countable (len_tUnit K) len_tObj
  intro W hW
  obtain ⟨b,hb,a⟩ := ((batteryFilter.mass _).and (eventually_countable_forall.mpr fun i =>
    h.eventually_covers (zero_lt_one.trans_eq (hW i).symm))).exists
  exact ⟨k b,(h.scales.len_eq _).trans hb,a⟩

end Slot

variable {I M L : Ac.{0}}
  [Tensor I] [Abel I] [Measured I] [TensorMeasured I]
  [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  [TensorMeasured K]
  {i : TFun N I} {m : TFun N M} {l : TFun N L}

namespace Stage

def Full (s : Stage i m k) : Prop :=
  (s.act.cut.range ⊔ s.low.cut.range).attain = ⊤

abbrev narrow (s : Stage i m k) (u : WireSquare l m) : Stage i l k :=
  ⟨s.act,u.seq s.low⟩

omit [Abel N] [Measured N] in
theorem Full.narrow {s : Stage i m k} (h : s.Full) {u : WireSquare l m}
    (hu : u.cut.range.attain = ⊤) :
    (s.narrow u).Full := by
  let H := (s.act.cut.range ⊔ (u.seq s.low).cut.range).attain
  have hl : u.cut.range ≤ s.low.cut.comap H := by
    rintro X _ ⟨p,rfl⟩
    have hv : (u.seq s.low).cut.range ≤ H := le_sup_right.trans (Sub.le_attain _)
    exact hv ⟨p, by rw [u.seq_cut]; rfl⟩
  have ha := Sub.attain_le hl (s.low.cut.attainClosed_comap (Sub.attainClosed_attain _))
  rw [hu] at ha
  apply top_unique
  rw [← h]
  apply Sub.attain_le _ (Sub.attainClosed_attain _)
  apply sup_le (le_sup_left.trans (Sub.le_attain _))
  rintro X _ ⟨p,rfl⟩
  exact ha (Sub.mem_top p)

theorem Full.detects [CaptureAPI] [RankGenerationAPI]
    {s : Stage i m k} (h : s.Full)
    (hi : Slot i) (hm : Slot m) (hk : Slot k)
    (c : CountableInterFilter (batteryFilter (len N))) :
    s.arena.field.Detects := by
  apply s.arena.detects hk.obj (hk.stock c)
  apply top_unique
  change (⊤ : k.wireSys.Sub) ≤ s.arena.hull
  rw [← h]
  apply Sub.attain_le _ (Sub.attainClosed_attain _)
  apply sup_le
  · rintro _ _ ⟨p,rfl⟩; exact s.act_hull hi.compress p
  · rintro _ _ ⟨p,rfl⟩; exact s.low_hull hm.compress p

end Stage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
