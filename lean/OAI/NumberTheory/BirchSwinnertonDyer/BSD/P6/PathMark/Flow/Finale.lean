module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.PathFTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Album.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Fret
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.QPReader
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# Variation of the path filtration
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open CategoryTheory BSD.Plate Bar BSD.Common TruncPath
open scoped Analytic

local notation "b" => RingHom.id ℂ
local notation "V" => SNC.wind b

def listen : Hear where
  per := Dia.globPer
  lin := Dia.globPer_linear
  bij := Dia.globPer_bijective
  natural := Dia.globPer_natural
  cup := Dia.globPer_cup

@[instance_reducible] def atlas : ScaleBook V where
  mh D := D.compactMHS
  good D := D.compactMH_good
  part D := D.compactMH.into_part
  finite D := (D.inside.finiteType_pt b).finite_self ℂ
  natural f := f.compactMH_pull
  cup D E := D.compactMH_product E
  iso D E := D.inside.ptCup_bijective E.inside b ℂ
  ground D x := by
    change x ∈ D.compactMH.F 0
    rw [D.compactMH_f_top]; exact DG.Sub.mem_top

@[instance_reducible] def logs (p : ℕ) : (soap V).Sub := SNC.LogF b p

lemma logs_mul (p q r : ℕ) (h : r ≤ p+q) :
    (soapCup V).Respects (logs p) (logs q) (logs r) :=
  have l : (r : ℤ) ≤ p+q := by omega
  fun K _ hx _ hy => K.directF_anti b l (K.directF_mul b hx hy)

lemma logs_thin (K) (p : ℕ) (x) (h : x ∈ (logs (p+1)).obj K)
    (d : ((soap V).obj K).Deg p x) : x = 0 :=
  d.eq.symm.trans (K.directF_le_tail b (p+1 : ℕ) h p (by omega))

@[instance_reducible] def pages (D : Dia (SNC ℂ)) (p : ℕ) : (D.eval (soap V)).Sub :=
  (logs p).eval D

lemma strict (K p) : ((logs p).obj K).Adapted :=
  (K.directF_tracks p).adapted

lemma reads (D) : (atlas.port listen D).Reads (pages D) :=
  fun p x => ((D.logF_tracks p).mem x).symm

@[instance_reducible] def disc (K : SNC ℂ) [K.U.space.IsAffineCurve] (a) :
    Album V K a where
  prod := ((SNC.preserves_inside ℂ).comp (QP.preserves_toScene b)).comp
    SceneCat.preserves_forget
  pt := SNC.trivial ℂ
  term := SNC.trivialIsTerminal ℂ
  dot := dot_trivial b
  rose := rose K.U b
  lift z := SNC.fromPure _ (K.U.seat z)
  tip z _ := K.U.tip_seat_id z
  hear := listen
  book := atlas
  log := logs
  strict := strict K
  one := K.directF_one b le_rfl
  thin := logs_thin
  anti := fun _ _ h => K.directF_anti b (Int.ofNat_le.mpr h)
  cup := logs_mul
  page := pages
  get _ _ _ := Theory.Sub.mem_eval
  pull D E p t _ h := (logs p).pull_mem_eval D E t h
  reads := reads

open Filter
open scoped _root_.Topology

lemma cusp (K : SNC ℂ) {u v} (h : K.Cusp b u v) (p) (w) (m : w ∈ K.directF b p) :
    ∃ C : ℝ, ∀ z : ℂ, z.re ≤ -C →
      ‖show Blade ℂ from (Room ℂ).pull (K.air b) (u ∘ Complex.exp) w.val z‖ ≤ C := by
  obtain ⟨r, rpos, s⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_nhdsWithin_iff.mp h.punctured)
  obtain ⟨c, hc⟩ := h.exp_bound (m.2 _) ((K.air b).dR_good w)
    (d := Real.log r) (fun z nz l => (s (by simpa [Real.exp_log rpos] using l) nz).smooth)
  have le : -max c (-Real.log r) ≤ Real.log r := by
    simpa using neg_le_neg (le_max_right c (-Real.log r))
  exact ⟨_,fun z l => (hc z (l.trans le)).trans (le_max_left ..)⟩

lemma form (K : SNC ℂ) [K.U.space.IsAffineCurve] (a p w)
    (m : w ∈ (disc K a).scale.f p) : w ∈ K.directF b p := by
  change w ∈ (disc K a).page (Dia.of K) p at m
  rw [(disc K a).page_of] at m
  exact m

lemma hol (K : SNC ℂ) (x : ℂ → K.U.space.pts ℂ) (z)
    (h : K.U.space.AnalyticPtAt x z) :
    (Salon ℂ).HolAt (K.air b) x z := K.U.space.holAt_iff_analytic.mpr h

lemma fret (K : SNC ℂ) [K.U.space.IsAffineCurve] (a) :
    Fret (disc K a).scale K.j.hom where
  smooth x z h := (hol K x z h).smooth
  high x z h w m := by
    have hm : w ∈ K.directF b 1 := form K a _ _ m
    exact (hol K x z h).high_pull
      (Scene.High.apply ((K.mem_directF b).mp hm).1 (x z))
  growth u v hv e p w m := cusp K
    (u:=u) (v:=v) ⟨K.X.space.holAt_iff_analytic.mpr hv, e⟩ _ _ (form K a _ _ m)

lemma good (K : SNC ℂ) [K.U.space.IsAffineCurve] (a d)
    (unit : 1 ∈ (disc K a).flag d a) :
    GoodFil K.U.space d a ((disc K a).flag d) :=
  ((disc K a).band d).some.good _ listen.solvable (fret K a) unit

@[instance_reducible] def airReader {K : SNC ℂ} (S : Reader (SNC.trivial ℂ) K) :
    Reader (QP.trivial ℂ) K.U :=
  S.map _ (SNC.preserves_inside ℂ)

/-- Formula via compatibility of diagram mixed Hodge structures
with compactifications. -/
lemma route (K : SNC ℂ) (d : ℕ) (a : K.U.pt b)
    (S : Reader (SNC.trivial ℂ) K) (z)
    (e : ((airReader S).pt b).Ends a z) (x) :
    x ∈ K.U.pathF d a z ↔ ∀ y ∈ (S.W d).compactMH.F 1, e.pair d ℂ y x = 0 := by
  rw [← Dia.MH_inside₀]
  exact Reader.mem_pathF e x

lemma identified (K : SNC ℂ) [K.U.space.IsAffineCurve] (d a) :
    K.U.pathF d a = (disc K a).flag d := by
  funext z
  exact Submodule.ext fun x => route K d a ((disc K a).S z) z ((disc K a).ends z) x

lemma good_pathF (K : SNC ℂ) [K.U.space.IsAffineCurve] (d a) :
    GoodFil K.U.space d a (K.U.pathF d a) := by
  rw [identified]
  apply good
  rw [← identified]
  exact K.U.pathF_unit d a

public theorem finale (X : QP ℂ) [X.space.IsAffineCurve] (d) (a : X.pt (.id ℂ)) :
    GoodFil X.space d a (X.pathF d a) := by
  obtain ⟨K⟩ := (inferInstance : Nonempty X.Wrap)
  exact good_pathF K.snc d a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
