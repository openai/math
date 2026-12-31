module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Warm
public import OAI.NumberTheory.Langlands.BlochKato.Section.AxisSign
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics

/-!
# Turning a bill

Choose one ordinary room to read relative external activations,
and for each remote slot its own room. Turn every slot simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent _root_.Filter _root_.Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Descent

def lamp (F : Fam B.D) (p : Bank B) : F.Glint :=
  ⟨_,p.1,B.far_nonneg p.1 p.2, B.deg_far_pos _ _⟩

end Descent

namespace Section.Framer

variable [F.Sound] [BasicAPI]
variable {ι : Type} [Finite ι] (R : Framer F ι) (l : List (Set ι))

lemma batch_near {d} {m n} (h : Near d m n) : Near d (R.batch l m) (R.batch l n) := by
  induction l with
  | nil => exact h
  | cons s l ih => exact R.grade_near s F.hasTwists ih

lemma batch_twist (d m) : R.batch l (twist d m) = twist d (R.batch l m) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [batch_cons,ih,R.grade_twist s F.hasTwists,batch_cons]
lemma batch_paste {κ : Type} {s : Finset κ} {d X z}
    (h : Paste F.free s d X z) : Paste F.free s d (R.batch l ∘ X) (R.batch l z) where
  near := by simpa only [R.batch_fixed l R.splits_free] using R.batch_near l h.near
  here i t := by
    obtain ⟨e,a,n⟩ := h.here i t
    exact ⟨e,a,R.batch_near l n⟩

variable [AxisAPI]

omit [BasicAPI] in
lemma chi_batch (m) : m.chi ≤ (R.batch l m).chi := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih => exact ih.trans (R.chi_grade s _)

lemma adm_batch {m} (h : m.Admissible) : (R.batch l m).Admissible := fun r => by
  obtain ⟨c,hc⟩ := h r
  exact ⟨c,fun d e n => by rw [← R.batch_twist]; exact (hc d e n).trans (R.chi_batch l _)⟩

lemma coin_batch {m} (h : Coin m) : Coin (R.batch l ∘ m) := fun p => by
  have x := R.near_batch (lamp F p) l (h p).near
  refine ⟨x,R.adm_batch l (h p).adm,le_antisymm (chi_nonpos_axis (B.far_mem_pr _ _)
    (!p.1) (by simp) x) ((h p).chi ▸ R.chi_batch l (m p))⟩

end Section.Framer
namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

def image (g : F.Glint) (x) := g.R.sun (C.hom.mapScore2 x)

namespace Meter

variable {C} (A : C.Meter) (g : F.Glint) (q : Dial C.Ext)
variable [F.Sound] [BasicAPI] [AxisAPI] [PaintAPI]

lemma batch_flame (l) {x : Score2 C.Ext} (hx : x.FiniteStep) :
    ∃ y : Score2 C.Ext, y.FiniteStep ∧ ∀ u, 0 ≤ u →
      (A.wheels q).batch l (C.ext.flame C.exact u x) = C.ext.flame C.exact u y := by
  induction l with
  | nil => exact ⟨x,hx,fun _ _ => rfl⟩
  | cons s l ih =>
    obtain ⟨y,hy,e⟩ := ih
    have z := BinGrade.binRank_finite q.frame s hy
    refine ⟨⟨_,z.bounded.l2⟩,z,fun u h => ?_⟩
    rw [Framer.batch_cons, e u h]
    exact C.ext.grade_flame C.exact A.std _ _ h hy.bounded

variable [OrdinaryAPI]
omit [AxisAPI] [BasicAPI] in
lemma image_eq {x : Score2 C.Ext} (hx : x.Bounded) :
    C.image g x = g.R.pt (C.ext.flame C.exact g.d x) := by
  symm
  exact F.pf.pt_paint (F.ord.isHeight g.nonneg _ g.pos) (X:=C.hom.mapScore2 x)
    (hx.mapScore _) (fun t => C.ext.actual_rankHom C.exact _)

variable [RoomAPI] [RRAPI] [Fintype B.Bad] {ι : Type} [Fintype ι]

lemma turn_bill {d : ι → B.D} (t : Tray d)
    {x : ι → Score2 C.Ext} {m : Mint F} (fx : Fine x) (hm : Coin m) :
    ∃ y : ι → Score2 C.Ext, Fine y ∧
      (∀ i, C.image g (y i) = A.turn g q (C.image g (x i))) ∧
      A.spin q (C.bill d x m) = C.bill d y (A.spin q ∘ m) := by
  choose y fy e using fun i => A.batch_flame q q.cuts (fx i)
  refine ⟨y,fy,?_,?_⟩
  · intro i
    rw [image_eq g (fy i).bounded,image_eq g (fx i).bounded,
      ← e i g.d g.nonneg,A.turn_pt]
    · rfl
    · exact (C.ext.flame_glow C.exact A.std g.nonneg (fx i).bounded).near g.nonneg A.std (fx i)
  · refine Paste.unique ?_ (A.paste t fy ((A.wheels q).coin_batch _ hm))
    have chips : C.chips d y (A.spin q ∘ m) = A.spin q ∘ C.chips d x m := by
      funext i; cases i with
      | inl i => exact (e i _ (t.slot i).nonneg).symm
      | inr _ => rfl
    rw [chips]
    exact (A.wheels q).batch_paste _ (A.paste t fx hm)
variable [SunAPI]

omit [PaintAPI] [RRAPI] [Fintype B.Bad] in
lemma roll_limit {q : ℕ → Dial C.Ext} {x y : Score2 C.Ext}
    (o : ConeOpposite x y) (trim : ∀ n, (q n).Trims x y)
    (approx : Tendsto (fun n => (q n).up) atTop (𝓝 x))
    {z w} (warm : C.Warms g x y z w) {p : ℕ → g.R.Room} (l : Tendsto p atTop (𝓝 z)) :
    Tendsto (fun n => A.turn g (q n) (p n)) atTop (𝓝 w) := by
  refine (A.turn_limit g o trim approx warm).congr_dist ?_
  have k : Tendsto (fun n => dist z (p n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=z)).dist l
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa using (A.turn_lip g (q n)).dist_le_mul z (p n)) k

include A

lemma price_warm (iso : Isometry (C.image g)) {d : ι → B.D} (t : Tray d)
    {x y : Score2 C.Ext} (o : ConeOpposite x y)
    {a b : ι → Score2 C.Ext} {z w : Money F} (hz : Rich z)
    (wa : ∀ i, C.Warms g x y (C.image g (a i)) (C.image g (b i)))
    (wz : ∀ p, C.Warms (lamp F p) x y (z p) (w p)) :
    Rich w ∧ C.price d a z ≤ C.price d b w := by
  obtain ⟨q,r,l⟩ := Dial.exists_approx o
  obtain ⟨m,hm,lz⟩ := hz.approx
  let u n i := (a i).binApprox n
  have lu : Tendsto u atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i => (a i).tendsto_binApprox
  have fu n : Fine (u n) := fun i => (a i).finiteStep_binStep n
  let k n := A.spin (q n) ∘ m n
  have hk n : Coin (k n) := (A.wheels (q n)).coin_batch _ (hm n)
  choose v fv ev eb using fun n => A.turn_bill g (q n) t (fu n) (hm n)
  have lv : Tendsto v atTop (𝓝 b) := by
    refine tendsto_pi_nhds.mpr fun i => iso.isEmbedding.tendsto_nhds_iff.mpr ?_
    exact (A.roll_limit g o r l (wa i) ((iso.continuous.tendsto _).comp
      (tendsto_pi_nhds.mp lu i))).congr fun n => (ev n i).symm
  have lw : Tendsto (cash ∘ k) atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    exact (A.roll_limit (lamp F p) o r l (wz p) (tendsto_pi_nhds.mp lz p)).congr fun n =>
      A.turn_pt (lamp F p) (q n) (m:=m n p) (hm n p).near
  have hw : Rich w := isClosed_closure.mem_of_tendsto lw (.of_forall fun n => (hk n).rich)
  refine ⟨hw,le_of_tendsto_of_tendsto'
    (A.limit t hz (y:=m) (u:=u) (.of_forall fun n => ⟨fu n,hm n⟩) lu lz)
    (A.limit t hw (y:=k) (u:=v) (.of_forall fun n => ⟨fv n,hk n⟩) lv lw) (fun n => ?_)⟩
  refine EReal.toReal_le_toReal ?_ (A.adm t (fu n) (hm n)).finite (F.ax.chi_ne_top _)
  unfold k
  rw [← eb n]
  exact (A.wheels (q n)).chi_batch (q n).cuts _

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
