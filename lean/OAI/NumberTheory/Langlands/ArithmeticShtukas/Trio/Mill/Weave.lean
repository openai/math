module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Range

/-!
# Assembling the unary untilted seed
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

def jet (w : m.W) (a : ℝ) {n} {A B}
    (p : c.f.Fret n A B) :
    m.E.W.Mat (m.T a ⊗ₒ m.F A) (m.T a ⊗ₒ m.F B) :=
  match p with
  | .mk x _ _ _ => m.line w a (c.J.incl x)

def seed : Slots.Seed m.U c.guitar where
  T := m.T
  patch n g a := (m.spot a n g).T
  cut w a b := (m.snip a b).mat w
  incl b a := (m.whole b).incl (m.whole a)
  ins w a b := (m.stitch a b).mat w
  proj w a n g := (m.proj a n g).mat w
  rad w s a := (m.rad s a).mat w
  jet w a := m.jet w a

lemma geometry : m.seed.Geometry where
  rank_ae ha := .of_forall fun i => ((m.whole _).rank i).trans (m.size ha.le)
  cut_pure w _ _ _ _ := Thread.pure _ w
  cut_self w _ _ := Row.snip_mat_self _ w
  cut_cut w _ _ _ _ hb ha := Row.snip_mat_seq _ _ _ (m.mono hb) (m.mono ha) w
  incl_cut w _ _ _ ha := Row.incl_mat _ _ (m.mono ha) w
  cut_cross h _ _ _ hl hb ha := m.cut_cross h hl hb ha
  ins_pure w _ _ _ _ := Thread.pure _ w
  ins_monic w _ _ hb ha t := m.insert_monic hb.le ha w t
  ins_land w _ _ hb _ := m.insert_land hb.le _ w
  ins_cut w _ _ _ _ hl hb _ eq := m.insert_cut hl.le hb eq w

lemma radicals : m.seed.Radicals where
  rad_pure w _ _ _ _ := Thread.pure _ w
  cut_rad w _ hs _ _ _ ha := m.cut_rad w ha hs
  ins_rad w _ hs _ _ hb _ := m.insert_rad hb.le _ hs w
  rad_cross h _ hs _ _ hb ha := m.rad_cross h hb ha hs
  rad_delay hc hw _ _ _ ha := m.rad_delay ha hc hw _
  rad_reach z _ hs _ ha := m.rad_reach ha hs z
  rad_ker hs ha t := m.rad_ker hs ha t
  rad_stop ha hs := m.rad_stop ha hs

lemma jets [LevelSourceAPI] : m.seed.Jets where
  jet_pure w _ ha _ _ _ p := by
    obtain ⟨_,_,_,h⟩ := p
    exact m.line_free (track_fret h) w ha
  jet_lift _ _ _ _ _ _ _ _ p := by cases p; rfl
  cut_jet w _ _ hb ha _ _ _ p := by
    obtain ⟨_,_,_,h⟩ := p
    exact m.line_flow (track_fret h) (hb.trans_le ha) hb _
      (Row.snip_flow _ _ (m.mono ha)) w
  ins_jet w _ _ hb ha _ _ _ p := by
    obtain ⟨_,_,_,h⟩ := p
    exact m.line_flow (track_fret h) hb (hb.trans ha) _ (m.stitch_flow hb.le _) w
  rad_jet w _ hs _ ha _ _ _ p := by
    obtain ⟨_,_,_,h⟩ := p
    exact m.line_flow (track_fret h) ha ha _ (m.rad_flow hs _) w
  jet_cross hw _ _ hb ha _ _ _ p := by
    obtain ⟨_,_,_,h⟩ := p
    exact m.line_cross (track_fret h) hb ha hw

lemma patches [WindowCore] : m.seed.Patches where
  rank_patch_ae {a} ha n g _ := .of_forall fun i =>
    ((m.spot a n g).rank i).trans (by simp [spot,ha.le])
  proj_pure w _ _ _ _ _ := Thread.pure _ w
  proj_epic w a _ n g _ t := Row.snip_epic _ _ (m.shrink a n g) w t
  proj_jet p _ he := by
    obtain ⟨_,hx,_,h⟩ := p
    exact m.spark (track_fret h) hx _ he

namespace Row
omit [Serre.Available] [Brew]
variable {m} (P Q R : m.Row) (i : m.I) (z : c.Pt)

def clip := (P.snip Q).run i z ≫ₐ Q.rise P i

lemma clip_left (h : Q ≤ R) (k : R ≤ P) :
    P.clip Q i z ≫ₐ P.clip R i z = P.clip Q i z := by
  unfold clip
  rw [← Q.rise_seq R P h k]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (R.rise P i),R.rise_snip P k,Mor.aid_seq]

lemma clip_right (h : Q ≤ R) (k : R ≤ P) :
    P.clip R i z ≫ₐ P.clip Q i z = P.clip Q i z := by
  unfold clip
  rw [← P.snip_seq R Q h k]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (R.rise P i),R.rise_snip P k,Mor.aid_seq]

lemma clip_self : P.clip P i z = aid _ := by
  rw [clip,P.snip_self,P.rise_self,Mor.aid_seq]
end Row

lemma frame {a} (ha : 0 < a) : m.seed.Frame a := by
  let p (i : m.I) (b : ℝ) : Mor (m.loom i a) (m.loom i a) :=
    if b = 0 then 0 else (m.whole a).clip (m.whole b) i (m.zero i)
  refine ⟨fun i b => c.A.W.wire.map (p i b), .of_forall fun i => ⟨?_,?_,?_⟩, ?_⟩
  · simp [p]; exact AF.map_zero ..
  · simp [p,ha.ne',Row.clip_self]; exact AF.map_aid ..
  · intro b hb
    refine ⟨fun _ _ _ =>
      (c.A.R.stored.move_passive ..).trans (c.A.R.stored.move_passive ..).symm,
      fun d hd => ?_⟩
    erw [← c.A.W.wire.map_seq]
    apply congrArg
    change p i b ≫ₐ p i d = p i _
    by_cases bz : b = 0
    · subst b; rw [min_eq_left hd.1]; simp [p]
    by_cases dz : d = 0
    · subst d; rw [min_eq_right hb.1]; simp [p]
    rcases le_total b d with h|h
    · rw [min_eq_left h]; simp only [p,ite_eq_right bz,ite_eq_right dz]
      exact Row.clip_left _ _ _ _ _ (m.mono h) (m.mono hd.2)
    · rw [min_eq_right h]; simp only [p,ite_eq_right bz,ite_eq_right dz]
      exact Row.clip_right _ _ _ _ _ (m.mono h) (m.mono hb.2)
  intro b hb _
  simp only [p,ite_eq_right hb.ne']
  exact (m.U.bmat_wire _ _ _
    ((m.snip a b).tick .origin ≫ₐ (m.whole b).inc (m.whole a))).trans (m.lift.map_seq ..)

lemma lifting : m.seed.Lifting where
  frame ha := m.frame ha
  lifts_cut _ ha := Thread.lifts _ (Row.snip_poly _ _ (m.mono ha))
  lifts_incl {a b} _ _ := ⟨_, m.U.bmat_wire _ _ _ ((m.whole b).inc (m.whole a))⟩
  lifts_ins hb _ := Thread.lifts _ (m.stitch_poly hb.le _)
  lifts_rad hs _ _ := Thread.lifts _ (m.rad_poly hs _)
  lifts_proj _ n g _ := Thread.lifts _ (Row.snip_poly _ _ (m.shrink _ n g))

lemma laws [WindowCore] : m.seed.Laws := ⟨m.geometry,m.radicals,m.jets,m.patches,m.lifting⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
