module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Ping.Horizon
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Rowlock
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Kayak
import OAI.NumberTheory.Langlands.BlochKato.TP.ColorFactor

/-!
# From answers to vertex readings

Tune a vertex on a root-place sector through critical mass.
We show this tuning actually agrees throughout the sector,
and relates to the leaf tuning by an exact equation on nominals.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc.Ping
open Kiosk

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {i j : ℕ} {X Y : Test}
variable {N : Level} {P : Finset VPlace} {B : ℝ} {M : Coef}
variable (p : Ping J N P B M)

/-- Reading on a sector at critical duration. -/
def Hit (i : ℕ) (A : GField) (v : P) (g) (x) :=
  p.y i v - J.note M (verte i) v x ∈ J.bay M (verte i) v (lamina A v g)
    (S.b i / (lane A v g).weight)

lemma nil (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [MeasurableSpace K]
    [BorelSpace K] (i) : (verte i).cut K = ∅ := by simp [Test.cut,verte,Fan.test,Fan.vertex,Fan.leaves]

lemma reads (i A) (v : P) (g) : ∃! x, p.Hit i A v g x := by
  have t := J.tune (checker A v g) p.live.r.toPrimed (nil K i)
    (by rw [Pin.width_stud]; exact Place.weight_pos _) (p.warm i v)
  rw [Pin.width_stud] at t
  exact t

variable {ys : Chip N → S.nominal.val M}

def transport (ys) (v : P) (g) (x) :=
  p.c v g + S.nominal.map (p.a g) x - answer N ys g

lemma note_act (g) (v : P) x :
    (J.act (p.a g) X).loc v (J.note M X v x) =
      J.note M X v (S.nominal.map (p.a g) x) := by
  change (J.act _ _).loc _ ((J.curve M X).ev _ (J.nom _ _ _)) = _
  rw [Curve.Hom.comm,J.act_nom]
  rfl

lemma matches_edge (h : Edge X i j) (tuned : p.Tuned h ys) (v : P) (g x)
    (gray : ∀ φ ∈ X.labels, chip N (φ i * (φ j)⁻¹) = chip N g)
    (gc : ∀ φ ∈ X.labels, p.c v (φ i * (φ j)⁻¹) = p.c v g) :
    (J.thin M h.fst).loc v (p.y i v - J.note M (verte i) v (p.transport ys v g x)) =
    (J.thin M h.snd).loc v ((J.act (p.a g) _).loc v (p.y j v - J.note M (verte j) v x)) := by
  have e := tuned v
  rw [p.gap_eq h v g gray,p.whistle_const h v (p.crossed v).lc _ gc,
      p.whistle_const h v (answer_lc ys) _ (fun φ m => congrArg ys (gray φ m))] at e
  change J.note M X v (p.c v g) +
      (J.thin M h.snd).loc v ((J.act (p.a g) _).loc v _) -
      (J.thin M h.fst).loc v _ = J.note M X v (answer N ys g) at e
  rw [map_sub,J.thinner_note,transport,map_sub,map_add,← e,map_sub,p.note_act,map_sub,J.thinner_note]
  abel

def Deep (A : GField) (v : P) :=
  Function.FactorsThrough (chip N) A.proj ∧ Function.FactorsThrough (p.c v) A.proj

lemma deep (v : P) : ∃ A, p.Deep A v :=
  ((eventually_factors_proj (chip_lc N)).and
    (eventually_factors_proj (p.crossed v).lc)).exists

/-- Transporting a successful reading agrees with the
root value on the entire target sector. -/
theorem carries [Stabilizers K] [SecondCountableTopology K] [HasContact K] [HaveSpray]
    (f : (S.F M).BasicWeft) (r : Pixel.ReceiptAPI K)
    (ne : i ≠ j) (tuned : ∀ X (h : Edge X i j), p.Tuned h ys)
    (A : GField) (v : P) (d : p.Deep A v)
    (g h x) (a : p.Hit j A v h x) :
    p.y i v - J.note M (verte i) v (p.transport ys v g x) ∈
      J.dark M (verte i) v (lamina A v (g*h)) := by
  let σ := (A.proj g)⁻¹
  have act : σ • lane A v (g*h) = lane A v h := by
    simp [σ,lane,mul_smul, sector_smul]
  refine (Submodule.mem_iInf _).mpr (fun t => (J.port M (verte i)).bay_anti _ _
    (le_max_left t 0) ?_)
  have n := le_max_right t 0
  apply J.rowlock p.live.r (nil K i) (checker A v (g*h)) (checker A v h) n
    (Submodule.sub_mem _ (p.warm i v) (J.lit_note ..))
    (J.act_tail (p.a g) _ v 0 (Submodule.sub_mem _ (p.warm j v) (J.lit_note M _ v x)))
    (J.bay_act (p.a g) (checker A v h) a)
  intro u ex
  obtain ⟨w,m,b⟩ := kayak f r ne A σ _ _ act (p.live.r.pos j) n ex
  let X := oar i j (A.rgb {σ}) w
  have e := oarEdge i j (A.rgb {σ}) w
  have k (φ) (l : φ ∈ X.labels) : A.proj (φ i * (φ j)⁻¹) = A.proj g := by
    have co : φ j * (φ i)⁻¹ ∈ A.rgb {σ} := (oar_Labels ne φ).mp l
    rw [← inv_inj, ← map_inv]
    simpa [σ] using co
  refine ⟨X,rfl,oar_leaves ne,?_,?_, e.fst,e.snd,
    p.matches_edge e (tuned _ e) v g x (fun _ l => d.1 (k _ l)) (fun _ l => d.2 (k _ l))⟩
  · change S.b j ≤ (X.edge K j).mass
    unfold X
    rw [oar_edge]
    exact m
  · apply (J.port M X).gain_guard (Pegs.tack X.rooted _)
      (Pegs.tack (e.snd.1.1 (verte j).rooted) _)
      ((tack_nonneg K _).mpr (smul_nonneg n (Pin.stud_nonneg _ _)))
    unfold X
    simp only [Test.cut,oar_leaves ne,Finset.coe_singleton,Set.image_singleton,oar_edge]
    rw [Set.pair_comm]
    exact b

/-- Decoding table. -/
structure Table where
  read : ℕ → P → AbsGal ℚ → S.nominal.val M
  localize i (v : P) : IsLocallyConstant (read i v)
  fixed i (v : P) g σ : read i v (g * v.val.loc.galMap σ) = read i v g
  shows i (v : P) (φ : Labels) :
    J.album.At φ (p.y i v) (J.note M (verte i) v (read i v (φ i)))
  rates i j : i ≠ j → ∃ r : Chip N → S.nominal.val M, ∀ v g h,
    read i v (g*h) = p.transport r v g (read j v h)

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [HaveSpray]

theorem decoded (f : (S.F M).BasicWeft) (elite : (S.F M).Elite)
    (r : Pixel.ReceiptAPI K) {L : J.album.Library} (book : L.Book)
    (hinge : ∀ g, S.P.Hinge (cask K N) g B) :
    Nonempty p.Table := by
  choose A d using p.deep
  choose s a using fun i (v : P) g => (p.reads i (A v) v g).exists
  have move i j (ne : i ≠ j) :
      (∃ r : Chip N → S.nominal.val M, ∀ v g h, s i v (g*h) = p.transport r v g (s j v h)) ∧
      (∀ (v : P) g, p.y i v - J.note M (verte i) v (s i v g) ∈
        J.dark M (verte i) v (lamina (A v) v g)) := by
    obtain ⟨ys,t⟩ := p.horizon ne book hinge
      (fun hc hb kc kb => elite.disjoint ne.symm hb hc kb kc)
    have h (v : P) g k := p.carries f r ne t (A v) v (d v) g k _ (a _ _ _)
    have eq v g k : s i v (g*k) = p.transport ys v g (s j v k) :=
      (p.reads i (A v) v _).unique (a _ _ _) (J.bay_dark _ _ _ _ _ (h v g k))
    refine ⟨⟨ys,eq⟩,fun v g => ?_⟩
    rw [← mul_one g,eq]
    exact h _ _ _
  have e i (v : P) : Function.FactorsThrough (s i v) (lane (A v) v) :=
    fun {g h} l => (p.reads i (A v) v g).unique (a _ _ _) (by
      simp only [Hit,lamina,l]
      exact a _ _ _)
  refine ⟨⟨s,fun i v => ?_,fun i v g σ => e i v ?_,fun i v φ => ?_,fun i j n => (move i j n).1⟩⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    exact fun g => ((lane_lc (A v) v).eventually_eq g).mono (fun _ h => e i v h)
  · rw [lane,lane,mul_smul,(basePt_fixed ..).mpr (Set.mem_range_self σ)]
  · obtain ⟨j,ne⟩ := exists_ne i
    exact J.shade_dark (M:=M) (X:=verte i) (g:=φ) ⟨_,checker (A v) v (φ i)⟩ rfl ((move i j ne.symm).2 v (φ i))

end Arc.Ping
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
