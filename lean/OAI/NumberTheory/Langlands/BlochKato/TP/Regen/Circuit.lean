module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Repeat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Wage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Berth
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Rank

/-!
# From the critical-width test to epicity

Apply Floater, iterate, and pay from wage.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Analysis.Langlands

open Studio Scale CX DC Studio.Fabric
open scoped Studio.Slices Studio.RowGrowth

variable {I : Batch} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {F : Fabric R (HD I G)}

def jewel (s : F.Spin) : F.Op F ∅ 0 :=
  (s.acts_all I.e (fun _ => .e)).op _

private lemma jewel_diag (s : F.Spin) (d) :
    (jewel s).diag d = s.act I.e ∅ d := by
  erw [jewel,Spin.act,dite_eq_left ⟨.e,.e⟩]
  rfl

private lemma idem (s : F.Spin) : jewel s * jewel s = jewel s := by
  refine Op.ext_diag fun d => ?_
  rw [Op.mul_diag,jewel_diag]
  exact (s.act_mul .e .e .e .e).symm.trans (by rw [I.e_mul])

variable {s : F.Spin} {r : HD I G} {m : F.Op F ∅ r}

private lemma rhyme (st : m.Stirs s s I.e) : (jewel s).Rhyme m m := by
  apply Op.ext
  intro d t h
  have dt : d+r ≤ t := by simpa using h
  rw [Op.pay_map,m.comp_map _ (add_zero _).le dt,(jewel s).comp_map _ dt (add_zero _).le]
  change (m.map dt).comp ((jewel s).diag d) = ((jewel s).diag t).comp _
  rw [jewel_diag,jewel_diag]
  exact Hom.ext_apply fun x => (st _ .e .e x).symm

lemma loops_stirs {f : I.Mix} (laid : Laid f r) (st : m.Stirs s s f) (k : ℕ) :
    (m.loops k).Stirs s s f := by
  have h (n : ℕ) : Laid f (n • r) := by
    induction n with
    | zero => rw [zero_smul]; exact .zero
    | succ n ih => rw [succ_nsmul]; exact ih.add laid
  induction k with
  | zero =>
    rw [Op.loops]
    apply Op.Stirs.pay
    intro d t l hd ht x
    rw [Op.id_map]
    exact s.act_up _ .empty hd ht _
  | succ k ih => exact (st.comp ih (h k)).pay _

def Cash (p : Panel G) (d : HD I G) : Prop :=
  POL' (fun n => tray p.P p.b (reps d n (I.first n)))

variable {p : Panel G}

private lemma cash (ok : p.OK) {d : HD I G} (lo : ∀ i, 0 ≤ (p.bed I).w d i)
    (hi : ∀ i, (p.bed I).w d i ≤ HB.natScale^17) :
    Cash p d := by
  have h (i) : POL (probe I ((p.bed I).w d i)) := by
    generalize hwi : (p.bed I).w d i = w
    have hw := hwi ▸ lo i
    have hu := hwi ▸ hi i
    have l : 0 ≤ probe I w := by
      unfold probe
      ultra [hw] with n hn
      exact hn _
    have u : probe I w ≤ N ^ 17 := by
      unfold probe N
      ultra [hu] with n hn
      exact hn _
    growth [huge_N,l,u]
  unfold Cash POL'
  rw [tray_product _ _ _ ok lo _ (Finset.Subset.refl _), div_eq_mul_inv]
  refine Moderate.mul ?_ ?_
  · generalize ((p.bed I).shift d).support = t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [Finset.prod_insert hi]; exact Moderate.mul (h i) ih
  · generalize Finset.prod _ p.b = c
    rw [show (uf.std c)⁻¹ = uf.std c⁻¹ by ultra; simp]
    growth [huge_N]


variable {x : ℕ} {b : HP I G}

/-- Critical-width test for one round. -/
def Circuit (p : Panel G) (s : F.Spin) (x : ℕ) (m : F.Op F ∅ (mark x b)) : Prop :=
  ∀ {d t a} (eq : d + mark x b = t), (p.bed I).Drape x a d t →
    Cash p d → Cash p t →
    ∀ y, ∃ z, F.fetch d t (mark x a) (m.Wmap eq.le z) = Op.Wdiag d (jewel s) y

variable {w : F.Op F ∅ (mark x b)}

private lemma float_step (ok : p.OK) (L : F.Aligned (p.bed I))
    (nn : 0 ≤ b) (pay : b ≤ wage) (test : Circuit p s x w)
    {d : HD I G} (rect : d.2 = 0)
    (floor : -(HB.natScale ^ 16) ≤ (p.bed I).w d x) (neg : (p.bed I).w d x ≤ 0)
    (lo : ∀ i, i ≠ x → 0 ≤ (p.bed I).w d i)
    (hi : ∀ i, i ≠ x → (p.bed I).w d i ≤ HB.natScale^17) :
    Hit w (jewel s) (le_refl (d + mark x b)) := by
  refine hit_float L rfl w _ _ nn rect rfl neg lo _ (neg_le.mp floor) ?_ _
  intro u v a _ dr eq ux uw
  have high (i) : (p.bed I).w v i ≤ HB.natScale^17 := by
    rw [eq,Bed.w_add]
    by_cases e : i = x
    · subst i
      rw [ux,show ((p.bed I).shift (mark x b)) x = b.width by simp]
      refine le_trans (add_le_add_right (HP.width_mono pay) _) ?_
      rw [wage_width]
      row_growth []
    · simpa [e,uw i e] using hi i e
  have mono := L.ok.w_mono dr.le
  exact test eq.symm dr (cash ok dr.high fun i => (mono i).trans (high i))
    (cash ok (fun i => (dr.high i).trans (mono i)) high)


/-- Arbitrarily many rounds, if cost each way below the wage. -/
theorem Circuit.epic (test : Circuit p s x w) (ok : p.OK) (L : F.Aligned (p.bed I))
    (nn : 0 ≤ b) (paid : ∀ k : ℕ, k • b ≤ wage)
    (st : w.Stirs s s I.e) (k : ℕ) (fee : k • mark x b ≤ (mark x wage : HD I G)) :
    Epic p s x ((w.loops k).pay fee) := by
  intro d t eq rect floor neg lo tiny y hy
  have dots := ((loops_stirs .e st k).pay fee).dots eq.le 1
  apply dots.lift hy
  suffices h : Hit (w.loops k) (jewel s) ((add_le_add_right fee d).trans eq.le) by
    obtain ⟨z,hz⟩ := h y
    rw [jewel_diag,s.mem_dot.mp hy] at hz
    exact ⟨z,hz⟩

  have hi i (e : i ≠ x) : (p.bed I).w d i ≤ HB.natScale^17 := by
    obtain ⟨n,hn⟩ := (tiny i e).nat_bound
    exact hn.trans (by row_growth [])
  let D (j : ℕ) := d + j • mark x b
  have rd j : (D j).2 = 0 := by simp [D,rect]
  have down j : d ≤ D j :=
    le_add_of_nonneg_right (nsmul_nonneg (mark_nonneg.mpr nn) j)
  have up j : D j ≤ t := by
    rw [←eq]
    unfold D
    rw [← map_nsmul]
    exact add_le_add_right (mark_le_mark.mpr (paid j)) _
  have dx j : (p.bed I).w (D j) x ≤ 0 :=
    (L.ok.w_mono (up j) _).trans neg
  have okd j i (e : i ≠ x) : 0 ≤ (p.bed I).w (D j) i :=
    (lo i e).trans (L.ok.w_mono (down j) _)
  refine Hit.extend (h₂ := (add_zero _).le.trans (up k))
    (idem s) (hit_rep (idem s) (rhyme st) k ?_) ?_ _
  · intro j _
    have pay : b ≤ wage := by simpa using paid 1
    refine float_step ok L nn pay test (rd j)
      (floor.trans (L.ok.w_mono (down j) _)) (dx j) (okd j) ?_
    intro i e
    simpa [D, ← map_nsmul, Bed.w_add,e] using hi i e
  · refine hit_inc L rfl (jewel s) _ (sub_nonneg.mpr (paid k)) (rd k) ?_ (dx k) (okd k)
      ((add_zero _).le.trans (up k))
    simp [D, ← eq]

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
