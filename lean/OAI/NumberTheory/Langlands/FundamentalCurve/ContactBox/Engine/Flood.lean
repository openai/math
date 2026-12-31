module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Theater
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film.Spare

/-!
# Lighting the labs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open _root_.Topology _root_.MeasureTheory

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [HasRoll] {S : Site K} (E : Engine S)
    {P : Pool K} (M : P.Layout) {I : Type} [Fintype I] (w : Shape I)

variable [T2Space K] (hb : 0 < M.b)

def spot (hb : 0 < M.b) (i : I) (A : Light K) : (E.lab M I).B.Mark :=
  E.spare P.U (fun n => M.chip n hb) (fun n => M.chip_free n hb) i A

lemma spot_beam (i j : I) (A B F : Light K) (ha : A.mass ≤ M.b) (hm : B.mass ≤ M.b)
    (hf : i = j → F.Away) (hs : A.Clears B F) :
    E.spot M hb i A ⊓ ((E.lab M I).test i j F).kerMark ≤ E.spot M hb j B := by
  rcases eq_or_ne i j with rfl|ne
  · rw [(E.lab M I).test_self _ (hf rfl)]
    intro w
    exact (E.reel M w).spare_self (fun n => M.chip_free n hb) (E.reads w (M.tray I ·)) i
      (fun _ => ha) (fun _ => hm) (hf rfl) hs
  have wide (w : Shape I) (h : S.Covers (w i) (w j) F) :=
    (E.lens w P.U (M.tray I ·) ne).ker_beam (M.catalog I i j F.ray) h (fun n => M.chip_free n hb)
      (fun _ => ha) (fun _ => hm) hs
  refine Street.Mark.le_eventually _ _ i fun w => ?_
  filter_upwards [S.eventually_covers (w j) F] with t ht h
  exact wide (w.set i t h) (by rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm])

omit [HasRoll] [Fintype I] in
lemma id_width (i) : w (Function.Embedding.refl I i) = w i := rfl

lemma spot_probe (i : I) (F : Light K) (h : F.mass ≤ M.b) (x) :
    rk ((E.spot M hb i F).val w ⊓ E.up M (id_width w) x) = F.mass / M.b * rk x :=
  (E.reel M w).spare_product (fun n => M.chip_free n hb) (E.reel (P.base 0) w)
    (E.upVia M (id_width w)) (fun n => M.chip_fresh n _ _ hb) i
    (fun _ => rfl) h x

lemma spot_zero (i : I) : (E.spot M hb i 0).val w = ⊥ := by
  have z : (0 : Light K).mass = 0 := integral_zero _ _
  symm
  apply eq_of_le_of_rk_ge bot_le
  have e := E.spot_probe M w hb i 0 (by rw [z]; exact hb.le) ⊤
  rw [map_top,inf_top_eq,z,zero_div,zero_mul] at e
  rw [rk_bot,e]

def torch (hb : 0 < M.b) : Torch (E.main P I) w M.b where
  extLab := E.lab M I
  up := E.up M (id_width w)
  pre_up := E.up_pre M (id_width w)
  packet i F := (E.spot M hb i F).val w
  zero := E.spot_zero M w hb
  compl i _ h :=
    (E.reel M w).spare_compl (fun n => M.chip_free n hb) i (fun _ => h)
  mono i _ _ le h :=
    (E.reel M w).spare_mono (fun n => M.chip_free n hb) i le (fun _ => h)
  probe := E.spot_probe M w hb
  distrib i _ h :=
    (E.reel M w).spare_distrib (fun n => M.chip_free n hb) (E.reel (P.base 0) w)
      (E.upVia M (id_width w)) (fun n => M.chip_fresh n _ _ hb) i (fun _ => h)
  beam i j A B F ha hm hf hs := E.spot_beam M hb i j A B F ha hm hf hs w
  power i j _ _ hf :=
    (E.reel M w).spare_power (fun n => M.chip_free n hb) (E.reads w (M.tray I ·)) i j
      (fun _ => rfl) hf

lemma lights {v : ℝ} (hv : 0 < v) : Nonempty (Torch (E.main P I) w v) :=
  ⟨E.torch (P.base v) w hv⟩

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
