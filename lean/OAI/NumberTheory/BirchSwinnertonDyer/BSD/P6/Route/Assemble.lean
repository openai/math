module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Return

/-!
# Assemble the detectors and their certificates

Combining pointwise harbor construction with the global estimates on
transition and column. (`Pack` given a motion conclusion)
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open Motion SharedCat Log

variable {k : ℤ}

namespace Chamber.Fleet.Meet

variable {D : Chamber W Motion.Place.cost} {F : D.Fleet k} {X : D.PointX} {p : PMor k X X}
  (S : Seed X p) {i : Motion.Place} (M : F.Meet X p i)
  (T : ∀ j, F.Link j) (hn : ∀ j, F.Sunk j (T j)) (h : ∀ j, F.Snakes j (T j))

lemma trade : (F.trade T).pull (berth i) = (M.harbor S T hn h).trade := by
  apply Trade.ext
  · funext q r n
    exact M.sound_post S q r n
  · funext j n
    exact (F.thread_η i j (T j) (hn j) n).symm
  · funext j n
    exact (F.thread_e i j (T j) (hn j) n).symm

variable (m : ℤ)

lemma rep_T : ((M.harbor S T hn h).trade.sail m).Represents ((F.chart T m).pull (i,·)) := by
  have r := (F.chart_rep T m).pull (berth i)
  rw [Trade.pull_sail,M.trade S T hn h] at r
  exact r

lemma rep_h : ((M.harbor S T hn h).trade.column m).Represents ((F.start T m).pull (i,·)) := by
  have r := (F.start_rep T m).pull (berth i)
  rw [Trade.pull_column,M.trade S T hn h] at r
  exact r

abbrev beacon := (M.harbor S T hn h).detector

def model : (M.beacon S T hn h).Model :=
  (M.harbor S T hn h).model (M.rep_T S T hn h k) (M.rep_h S T hn h k)

lemma cert (hm : m ≤ k-9) :
    ∃ c : Recovery (M.beacon S T hn h) (S.aim m (by omega)),
      c.Supported (D.S Finset.univ) := by
  let H := M.harbor S T hn h
  let Y := S.aim m (by omega)
  have e : (fun n => (H.P n).actual) = Y.P := funext (M.roster_P S)
  have b := H.closes hm
  rw [e] at b
  have d (n) := ((H.X.local_d n).mono (Finset.subset_univ _)).actual
  have p (n) : (Y.P n).Supported ((D.atIndex i).rel Finset.univ ()) := by
    rw [← e]
    exact ((H.works_P (Finset.subset_univ _)).support n).actual
  obtain ⟨c,hc⟩ := H.loom.recover (X := Y) (ready (D.atIndex i) _ (Finset.subset_univ _)) d p b
  exact ⟨c, hc.mono ((D.atIndex i).rel_le _ _)⟩

end Chamber.Fleet.Meet

public theorem assemble (D : Chamber W Motion.Place.cost)
    (F : D.Fleet k) {X : D.PointX} {p : PMor k X X} (seed : Seed X p)
    (hmix : ∀ i, Nonempty (F.Meet X p i))
    (T : ∀ j, F.Link j) (hn : ∀ j, F.Sunk j (T j)) (hsnake : ∀ j, F.Snakes j (T j))
    (test : WalkTest W) (m : ℤ) (hm : m ≤ k-9)
    (hw : ∀ t G, test t G → Walks G (F.chartCorner T) (F.startCorner T) (D.p aux)) :
    Nonempty (Pack (seed.aim m (by omega)) (D.S aux) (D.S Finset.univ) test (D.p aux)) := by
  let M i := (hmix i).some
  exact ⟨{
    q i := (M i).beacon seed T hn hsnake
    model i := (M i).model seed T hn hsnake
    walks := hw
    carrier _ := rfl
    supported i := ((M i).harbor seed T hn hsnake).supp_detector
    fine i := ((M i).harbor seed T hn hsnake).loom.fine
    cert i := (M i).cert seed T hn hsnake m hm }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
