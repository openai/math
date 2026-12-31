module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Larger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Mail
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack.PackPrice
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Releasing ticket credit along tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}
  {p : License} {t : Climate G W} {l : G → ℝ}

variable [IsTopologicalGroup G] {P : Pitch p t l}
open Orbit

namespace Flight
variable {i j : Bool} {n k : ℕ}
  {M : Menu G W P.B (P.H i) (P.H j) n} {ε : ℝ}

/-- The release test at one ticket. -/
def Drop (F : Flight P) (n : ℕ) {S : (P.H i).Act ⥤ (P.H j).Act} (T : Tags S)
    (δ : ℝ) (m : ℕ) : Prop :=
  ∀ (V : (P.H i).Act) (g : Office G), g.val ∈ F.R (n+1) →
    ∃ (p : Pack (S.obj V) T.Tag) (h : T.Tag → Office G),
      (∀ b, p.proj b ≫ p.incl b = (T.tap b).app V) ∧
      (∀ b, (h b).val ∈ F.R n) ∧
      (F.y m).stage i g V - δ * ((P.H i).P I).mass V ≤
        ∑ b, (F.y m).stage j (h b) (p.obj b)

def Warm (F : Flight P) (n : ℕ) : Set G :=
  {h | h ∈ Office G ∧ ∀ g ∈ F.R (n+1), h⁻¹*g ∈ F.R n}

def TipsFor (F : Flight P) (M : Menu G W P.B (P.H i) (P.H j) n) : Prop :=
  ∀ m k (g : Office G), g.val ∈ F.R k →
    Tips M (stage P.α (F.y m).root i) (stage P.α (F.y m).root j) (t.shift g (F.y m).w)

lemma tips (F : Flight P) (h : ∀ σ w, w ∈ P.K →
    Tips M (stage P.α (P.S.pin σ) i) (stage P.α (P.S.pin σ) j) w) : F.TipsFor M := by
  intro m k g hg
  let w := t.shift g (F.y m).w
  suffices ∀ r ∈ P.S.span, Tips M (stage P.α r i) (stage P.α r j) w from
    this _ (F.y m).mem
  intro r hr
  induction hr using Submodule.span_induction with
  | mem _ h' => obtain ⟨_,rfl⟩ := h'; exact h _ _ (F.valid k g hg m)
  | zero =>
    refine ⟨fun _ => .zero, fun V N b => ?_⟩
    change M.z.tipped _ (fun _ => 0) (_ * 0)
    rw [mul_zero]; exact .zero
  | add _ _ _ _ a b =>
    refine ⟨fun _ => (a.bow _).add (b.bow _), fun V N e => ?_⟩
    simpa only [← mul_add] using! (a.tags V N e).add (b.tags V N e)
  | smul c _ _ a =>
    refine ⟨fun _ => (a.bow _).mul_left c, fun V N e => ?_⟩
    simpa only [mul_left_comm c ((M.r N).lots.share e)] using! (a.tags V N e).mul_left c

lemma drops (F : Flight P) (st : Stable M t l P.V (F.Warm n)) (tips : F.TipsFor M)
    (h : ∀ a, Regular (P.fee i (n+1)) (P.fee j n) (M.shot a).E P.cost ε)
    (he : ε ≤ 1) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ a in atTop, ∀ᶠ m in atTop,
      F.Drop n ((M.shot a).tags (F.y m).n) δ m := by
  filter_upwards [M.z.uniform M.deg (show 0 < δ/4 by positivity)] with a ha
  filter_upwards [F.tends.eventually (st.sharp _ (half_pos hp))] with m hm V g hg

  let y := F.y m
  let N := y.n
  let L := (M.r N).lots
  have fit := st.fits N
  have fw (b) : L.forward g b ∈ F.R n := (fit.fits b).2 g hg
  let z (b) : Office G := ⟨_,(F.room n (fw b)).2⟩
  let pack (a) := (M.shot a).packs N V
  refine ⟨pack a,z,st.tap _ _ _,fw,?_⟩

  let mass := ((P.H i).P I).mass V
  let pay (a) := ∑ b, y.stage j (z b) ((pack a).obj b)
  let fee := ∑ b, L.share b *
    stage P.α y.root i (L.avg b (t.shift (z b) y.w)) V
  have tipped : M.z.tipped M.deg pay fee :=
    Zoom.tipped.sum (fun b => (tips m n (z b) (fw b)).tags V N b)
  have blur : |fee - y.stage i g V| ≤ δ/2 * mass :=
    Lots.blur fit hm (F.room _ hg).1 y.w (P.cashier _ y.mem i V)
      (Price.mass_nonneg ..) g.property (fun _ h => h.1) (y.modulus_at i V g)
  have bound (a) : |pay a| ≤ 2 * mass := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans
      (Finset.sum_le_sum fun _ _ => y.bound ..) ?_)
    rw [← (pack a).mass]
    exact glove_bill (h a).glove he _
  change y.stage i g V - δ * mass ≤ pay a
  linarith only [(abs_le.mp blur).1, (abs_le.mp (ha tipped bound)).1]

lemma ignites (F : Flight P) (tips : F.TipsFor M)
    (h : ∀ a, Ready (P.fee i (n+1)) (P.fee j n) (M.shot a).E (M.shot a).b P.cost ε)
    (spark : ∀ a, Sparks (entrants P.α P.S P.K i) (M.shot a).b P.cost ε k)
    (hp : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ a in atTop, ∀ m (g : Office G), g.val ∈ F.R (n+1) →
      Signal.Quick ((P.H i).P I) (M.shot a).b ε P.cost k ((F.y m).stage i g) := by
  filter_upwards [M.z.uniform M.deg (half_pos hp)] with a ha m g hg
  let y := F.y m
  refine spark a (y.stage i g) ⟨_,y.mem,_,F.valid _ g hg m,rfl⟩ (y.bound i g) fun V => ?_
  exact (ha ((tips m _ g hg).bow V) (fun b =>
    (y.bound i g _).trans (glove_bill (h b).glove he _))).trans (le_of_eq (by ring))

lemma place (F : Flight P)
    (step : j = !i) (hn : n < dawn P.B) (hk : 0 < k)
    {δ : ℝ} (hp : 0 < δ) :
    ∃ (E : Edge P.B (P.H i) (P.H j) n) (a : Bow (P.H i).Act)
      (T : ℕ → Tags E.S),
      Regular (P.fee i (n+1)) (P.fee j n) E P.cost δ ∧
      (∀ᶠ m in atTop, F.Drop n (T (F.y m).n) δ m) ∧
      (∀ e, Last (P.α j) (P.last j e _ F.floor) (P.fee i (n+1)).carry n E T) ∧
      Ready (P.fee i (n+1)) (P.fee j n) E a P.cost δ ∧
      ∀ m (g : Office G), g.val ∈ F.R (n+1) →
        Signal.Quick ((P.H i).P I) a δ P.cost k ((F.y m).stage i g) := by
  subst j
  have d : 0 < min δ 1 := lt_min hp zero_lt_one
  obtain ⟨M,s,t,h⟩ := P.order i n hn k hk _ d (min_le_right ..) _ F.floor
    (F.Warm n) (F.wind n)
  obtain ⟨b,drop,q⟩ := ((F.drops s (F.tips t) (fun a => (h a).1)
      (min_le_right ..) hp).and
    (F.ignites (F.tips t) (fun a => (h a).2.1) (fun a => (h a).2.2.1)
      d (min_le_right ..))).exists
  obtain ⟨r,x,_,l⟩ := h b
  exact ⟨_,_,_, r.mono (min_le_left ..) (by linarith [P.large]), drop, l,
    x.mono (min_le_left ..), fun m g hg => quick_mono (q m g hg) (min_le_left ..)⟩

end Flight

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
