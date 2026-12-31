module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Grade

/-!
# Reel criterion for a source
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

open _root_.MeasureTheory Filter _root_.Topology

variable {I C : Type} [Finite I] [Finite C]

def board (z : Reel S K) (p : ℝ → WinRead S) (w : Shape I) (v : Magazine C) (shade : I → z.Color) :
    Board K I C where
  raw := z.raw ⟨w,v,shade⟩
  active i := z.play i ((⟨w,v,shade⟩ : Line _ _ _).erase i) (p (w i))

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]

/-- Local packet inequalities on a chip, or a chip with a passive slot.
One within a sector, one with a sector limit. -/
structure Checks (B : Site K) (p : ℝ → WinRead S) (z : Reel S K) (e : ℕ → z.Color) : Prop where
  same {s} {c : Cartridge} (hs : 0 < s) (hc : 0 < c.width)
      (A F : Light K) (hf : A.mass + F.mass ≤ c.width)
      (hd : Disjoint (tsupport A) (tsupport F)) :
    rk (rev (z.center (p s) c A ⊔ z.center (p s) c F)) ≤
      (∫ x, A.pr.crossing F.pr x ∂B.lam) / c.width / s
  beam {s} {c : Cartridge} (hs : 0 < s) (hc : 0 < c.width)
      (A F Y : Light K) (ha : A.mass ≤ c.width) (hf : F.mass ≤ c.width)
      (hy : Y.Away) (k : A.Clears F Y) :
    z.center (p s) c F ≤ z.center (p s) c A ⊔ (p s).mark (B.depth Y) _
  cross {s t} {c : Cartridge} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c.width)
      (A F : Light K) (hf : A.mass + F.mass ≤ c.width)
      (r) (hr : (∫ x, A.pr.crossing F.pr x ∂B.vol) / c.width / s < r) :
    ∀ᶠ n in atTop, rk (rev (z.left (p t) (e n) s c A ⊔ z.right (p t) (e n) s c F)) ≤ r
  slit {s t} (hs : 0 < s) (ht : 0 < t) :
    ∃ b : ∀ n, z.Splice B (p t) (e n) s t, ∀ F, B.Covers s t F →
      Tendsto (fun n => rk (rev ((b n).slit F))) atTop (𝓝 (B.toll F / s))

structure Streaming (B : Site K) (p : ℝ → WinRead S) (z : Reel S K) (e : ℕ → z.Color) : Prop
    extends Checks B p z e where
  good d : (p d).Good d
  valid : z.Valid
  showing {d} (hd : 0 < d) : z.Showing (p d) d
  strips : Strips p
  warp (a) (ha : a ∈ B.D) :
    ∃ f, z.Turn f a ∧ WinRead.Warp p p (fun x => f x) (TimeGroup.scale a)
  exposed {I C : Type} [Finite I] [Finite C] (l : Line z.σ I C) :
    (z.raw l).Exposed l.w l.v
  coalesces {I C : Type} [Finite I] [Finite C] (w : Shape I) (v : Magazine C) (u : ℕ → I → z.Color)
      (i x) (eq : (fun n => u n i) = e) :
    Tendsto (fun n => ((z.board p w v (u n)).active i).score x -
      (z.board p w v (u n)).raw.score x) atTop (𝓝 0)

namespace Streaming

variable {B : Site K} {p : ℝ → WinRead S} {z : Reel S K} {e : ℕ → z.Color} (h : Streaming B p z e)
    (w : Shape I) (v : Magazine C)
include h

lemma upper (i j c) (A F : Light K) (hf : A.mass + F.mass ≤ v c)
    (hd : i = j → Disjoint (tsupport A) (tsupport F))
    (r) (hr : B.query i j A F / v c / w i < r) :
    ∀ᶠ n in atTop, let X := (z.board p w v (fun _ => e n)).active j
    rk (X.packet i c A ⊓ X.packet j c F) ≤ r := by
  unfold Site.query Site.measure at hr
  split at hr
  next he =>
    subst i
    filter_upwards with n
    dsimp only [board]
    rw [play_car _ _ _ (h.good _),play_car _ _ _ (h.good _)]
    refine le_trans ?_ hr.le
    let l : Line z.σ I C := ⟨w,v,fun _ => e n⟩
    let f := put z.W (p (w j)).ten ((l.erase j).car c)
    change rk (rev (f (z.center (p (w j)) (v.label c) A) ⊔ f (z.center (p (w j)) (v.label c) F))) ≤ _
    erw [← SupHomClass.map_sup]
    unfold f
    rw [tint_read _ (h.good _) (w.pos j) (h.valid.room _)]
    exact h.same (w.pos j) (v.pos c) A F hf (hd rfl)
  next he =>
    filter_upwards [h.cross (w.pos i) (w.pos j) (v.pos c) A F hf _ hr] with n le
    let a : ExceptOne j := ⟨i,he⟩
    dsimp only [board]
    rw [via_left _ _ _ (h.good _) a,via_right _ _ _ (h.good _) a, ← InfHomClass.map_inf,
      via_rank _ _ _ (h.good _) a c h.valid (w.pos _)]
    exact le

variable [S.Independent]

lemma sound (shade) : (z.board p w v shade).Sound w v :=
    let l : Line z.σ I C := ⟨w,v,shade⟩
    Stage.sound (h.valid.ground l) (h.exposed l)
      (fun i => Showing.focus i l h.valid (h.showing (w.pos i)))
      (fun i => h.valid.passive l i (h.good _) (h.showing (w.pos i)).lights (w.pos i))

lemma good_board :
    Board.Good atTop (fun n => z.board p w v (fun _ => e n)) w v B where
  sound _ := h.sound w v _
  coalesces i x := h.coalesces w v (fun n _ => e n) i x rfl
  upper := h.upper w v
  beam n i c A F Y ha hf hy k := by
    let l : Line z.σ I C := ⟨w,v,fun _ => e n⟩
    dsimp only [board]
    rw [play_car _ _ _ (h.good _),play_car _ _ _ (h.good _),play_mark]
    have q := OrderHomClass.mono (put z.W (p (w i)).ten ((l.erase i).car c))
      (h.beam (w.pos i) ((l.erase i).v.pos c) A F Y ha hf hy k)
    rw [SupHomClass.map_sup,put_mark _ (h.good _)] at q
    exact q
  slit i j ne := by
    obtain ⟨b,hb⟩ := h.slit (w.pos i) (w.pos j)
    refine ⟨fun n => (b n).rough j ⟨i,ne⟩ ⟨w,v,fun _ => e n⟩ h.valid (h.showing (w.pos j)),
      fun F hf => (hb F hf).congr (fun n => ?_)⟩
    exact ((b n).rough_rank j ⟨i,ne⟩ ⟨w,v,fun _ => e n⟩ h.valid (h.showing (w.pos j)) F).symm

def source (h : Streaming B p z e) : Source (atTop : Filter ℕ) B where
  board w v n := z.board p w v (fun _ => e n)
  good w v := h.good_board w v
  pad w v _ _ _ _ w' v' f g hw hv n :=
    h.valid.pad ⟨w,v,fun _ => e n⟩ ⟨w',v',fun _ => e n⟩ f g hw hv (fun _ => rfl)
  turn w w' v i a ha ho hw n := by
    obtain ⟨_,u,k⟩ := h.warp (a i) ha
    exact Reel.turn i a ho h.valid u ⟨w,v,fun _ => e n⟩ ⟨w',v,fun _ => e n⟩ hw rfl rfl h.good h.good k
  slice u w v s n := Reel.slice (z := z) h.good h.strips ⟨u,v,fun _ => e n⟩ ⟨w,v,fun _ => e n⟩ s rfl rfl

end Streaming

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
