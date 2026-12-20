module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Stairs
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Zone

/-!
# Archimedean folding independent of window

A family of finite neutral flags fits in some finite window. Apply
the retention recipe using the decomposition of the tape by zones.
The projection from this retention is independent of the window.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR Set C14.Beacon


theorem Recipe.term_eq {W : Coh} [W.Metric] [W.Strict] [BackAPI] [BackLocal]
    {ι : Type} [Fintype ι] {v : W.Place} {b h s : ℝ} {A L : W.C.Ob} {D x}
    (r : Recipe v b h A L D x) (i : ι) (hs : s ∈ Icc b (b+h)) :
    term v b h A L D x i s =
      v.bar h A ((x i).cut s) ⊛ (v.bred h L).full ⊓
      (v.bred h A).full ⊛ D i ⊓ v.pfx h (A*L) (s-b) := by
  have p := sub_nonneg.mpr hs.1
  have l : s-b ≤ h := by linarith only [hs.2]
  rw [v.pfx_mul_left p l, inf_assoc, ← rmul_inf le_rfl (r.block i) (by wt),
    exchange_rmul (by wt) (inf_le_left.trans (r.block i)), term]

variable {σ : Type} [Fintype σ]

structure Partition (Z : σ → Zone none) : Prop where
  orth : Pairwise (Function.onFun Disjoint Z)
  sup : Finset.univ.sup Z = ⊤

def weights (Z : σ → Zone none) (i : σ) := (Z i).weight

variable {W : Coh} [W.Zonal]
local notation "v" => Coh.place W none

section
variable (Z : σ → Zone none)

def pieces (W : Coh) [W.Zonal] (h : ℝ) (i : σ) :=
  W.zoneCut (Z i) ((W.place none).bred h 1)

variable (b h : ℝ) (A : W.C.Ob) (x : σ → Fl W)

def zterm (i : σ) (s : ℝ) :=
  (v).bar h A ((x i).cut s) ⊓ W.zoneCut (Z i) ((v).bred h A) ⊓ (v).pfx h A (s-b)

def keep := retain v b h A 1 (pieces Z W h) x

def out := project v b h A (keep Z b h A x)

structure Window : Prop extends Partition Z, Family W A x where
  pos : 0 < h
  cap (i) : (x i).InCap b (b+h)

end

variable {Z : σ → Zone none} {b h : ℝ} {A : W.C.Ob} {x : σ → Fl W}

namespace Window
variable (w : Window Z b h A x)
include w

theorem mono {c k} (lo : c ≤ b) (hi : b+h ≤ c+k) : Window Z c k A x :=
  ⟨w.toPartition, w.toFamily, by linarith only [lo,hi,w.pos],
    fun i => (w.cap i).mono lo hi⟩

theorem nonneg : 0 ≤ h := w.pos.le

variable [BackAPI]

theorem recipe : Recipe v b h A 1 (pieces Z W h) x :=
  ⟨w.toFamily, ⟨W.extended _, W.place_weight _⟩, w.pos,
    W.register_one, W.direct_zoneCut ((v).local_bred w.nonneg 1) w.orth w.sup, w.cap⟩

theorem weight (i) : W.bmass (pieces Z W h i) / h = weights Z i := by
  rw [pieces, weights, W.bmass_zoneCut_tape _ w.nonneg, mul_div_cancel_right₀ _ w.pos.ne']

variable [BackLocal]

theorem target : Target v h A (keep Z b h A x) := by
  simpa only [mul_one, keep] using w.recipe.target

theorem mean :
    (out Z b h A x).mean = ∑ i, (x i).mean * weights Z i := by
  simpa only [r_one, mul_one, out, keep, w.weight] using w.recipe.mean

theorem mass :
    W.bmass (keep Z b h A x) = W.r A * ((∑ i, (x i).mean * weights Z i) - b) := by
  simpa only [r_one, mul_one, keep, w.weight] using w.recipe.mass

variable {s : ℝ}

theorem term_eq (i) (hs : s ∈ Icc b (b+h)) :
    term v b h A 1 (pieces Z W h) x i s = zterm Z b h A x i s := by
  rw [w.recipe.term_eq i hs, pieces,
    ← W.zoneCut_mul_left _ _ ((v).local_bred w.nonneg 1), ← (v).bred_mul w.nonneg,
    ← (v).rmul_full_bred w.nonneg ((v).bar_le ..), Ob.back_one,
    rmul_one ((v).bar_le ..), mul_one, zterm]

theorem le_keep (i) (hs : s ∈ Icc b (b+h)) :
    zterm Z b h A x i s ≤ keep Z b h A x := by
  rw [← w.term_eq i hs]; exact w.recipe.le_retain i hs

theorem induction {P : W.C.Back.Cut → Prop} (bot : P ⊥)
    (sup : ∀ ⦃U V⦄, U ≤ ((v).bred h A).full → V ≤ ((v).bred h A).full →
      P U → P V → P (U ⊔ V))
    (one : ∀ i s, s ∈ Icc b (b+h) → P (zterm Z b h A x i s)) :
    P (keep Z b h A x) := by
  refine w.recipe.induction bot ?_ ?_
  · rw [mul_one]; exact sup
  · intro i s hs; rw [w.term_eq i hs]; exact one i s hs

theorem keep_le {U} (one : ∀ i s, s ∈ Icc b (b+h) → zterm Z b h A x i s ≤ U) :
    keep Z b h A x ≤ U :=
  w.induction (P := (· ≤ U)) bot_le (fun _ _ _ _ => sup_le) one

/-! ### Extending the window -/

variable {c k : ℝ}

private theorem expand_right (l : h ≤ k) :
    out Z b h A x = out Z b k A x := by
  have p := w.nonneg
  have q := p.trans l
  have w' := w.mono le_rfl (add_le_add le_rfl l)
  rw [out, out, w.target.expand_right l]
  congr 1
  have u := w.target.le
  refine ((v).strict_bred q A).eq_of_eq w'.target.le ?_
    (by rw [W.bmass.map_mono_arr (by wt) (by wt), w.mass, w'.mass])
  rw [map_le_iff_le_comap (by wt)]
  refine w.keep_le ?_
  intro i s hs
  rw [← map_le_iff_le_comap ((w.le_keep i hs).trans (by wt))]
  refine le_trans ?_ (w'.le_keep i (s:=s) ⟨hs.1, hs.2.trans (add_le_add le_rfl l)⟩)
  unfold zterm
  refine le_inf (le_inf ?_ ?_) ?_
  · refine ((v).paste h k A).map_mono (inf_le_left.trans inf_le_left) |>.trans ?_
    rw [← (W.extended _).frontPart_bar p l (w.recipe.cut_host i s),
      (v).map_frontPart]; exact inf_le_right
  · exact (((v).paste h k A).map_mono (inf_le_left.trans inf_le_right)).trans
      (W.map_zoneCut_le _ ((v).local_bred p _) ((v).local_bred q _) (by wt))
  · exact (((v).paste h k A).map_mono inf_le_right).trans_eq
      ((v).map_paste_pfx (sub_nonneg.mpr hs.1) (by linarith only [hs.2]) l A)

omit w in
private theorem expand_left (p : 0 ≤ s) (l : s ≤ h)
    (w : Window Z (b+s) (h-s) A x) :
    out Z (b+s) (h-s) A x = out Z b h A x := by
  have w' : Window Z b h A x := w.mono (by linarith only [p]) (by ring_nf; exact le_rfl)
  have q := p.trans l
  rw [out, out, w.target.expand_left p l]
  congr 1
  symm
  refine ((v).strict_bred q A).eq_of_eq (by wt) ?_ ?_
  · refine w'.keep_le ?_
    intro i t ht
    rcases le_total t (b+s) with le|le
    · exact inf_le_right.trans (((v).pfx_mono (sub_nonneg.mpr ht.1)
        (by linarith only [le]) l A).trans
        (paste_le_tailPre p l w.reg.bundle w.target.le))
    · rw [← (v).tailPart_le_iff p l ((w'.le_keep i ht).trans w'.target.le) w.target.le]
      refine le_trans ?_ (w.le_keep i (s:=t) ⟨le, by linarith only [ht.2]⟩)
      have m := (v).tailPart_mono s h A
      unfold zterm
      refine le_inf (le_inf ?_ ?_) ?_
      · exact (m (inf_le_left.trans inf_le_left)).trans_eq
          ((W.extended _).tailPart_bar p l (w.recipe.cut_host i t))
      · exact (m (inf_le_left.trans inf_le_right)).trans (W.tailPart_zoneCut_le _ p l A)
      · rw [show t-(b+s) = t-b-s by ring]
        exact (m inf_le_right).trans_eq ((v).tailPart_pfx p (by linarith only [le])
          (by linarith only [ht.2]) w.reg.bundle)
  · rw [bmass_tailPre w.recipe.n p l w.reg.bundle w.target.le, w'.mass, w.mass]
    ring

theorem expand (lo : c ≤ b) (hi : b+h ≤ c+k) :
    out Z b h A x = out Z c k A x := by
  let s := b-c
  have e : c+s = b := by dsimp [s]; ring
  have l : h ≤ k-s := by linarith only [hi,e]
  rw [w.expand_right l]
  rw [← e]
  apply expand_left (sub_nonneg.mpr lo) (by linarith only [l,w.pos])
  rw [e]
  exact w.mono le_rfl (add_le_add le_rfl l)

theorem out_eq (q : Window Z c k A x) :
    out Z b h A x = out Z c k A x := by
  let d := max (b+h) (c+k) - min b c
  rw [w.expand (k:=d) (min_le_left b c), q.expand (k:=d) (min_le_right b c)] <;>
    simp [d]

end Window

/-- Canonical choice of projection, used wherever a window exists. -/
def fold (W : Coh) [W.Zonal] (Z : σ → Zone none) : Fold W σ :=
  ⟨fun A x => Classical.epsilon fun F => ∀ b h, Window Z b h A x → out Z b h A x = F⟩

theorem Window.fold_eq [BackAPI] [BackLocal] (w : Window Z b h A x) :
    fold W Z A x = out Z b h A x := by
  have e : ∃ F, ∀ b h, Window Z b h A x → out Z b h A x = F :=
    ⟨_, fun _ _ q => q.out_eq w⟩
  exact (Classical.epsilon_spec e b h w).symm

namespace Partition
variable (z : Partition Z)
include z

theorem centered (u : Good W A x) : Window Z (-1) 2 A x :=
  ⟨z, u.toFamily, by norm_num, fun i => by norm_num; exact u.small i⟩

theorem window (u : Family W A x) : ∃ b h, Window Z b h A x := by
  choose l r hr using fun i => (u.test i).simple.inCap
  obtain ⟨a,ha⟩ := (finite_range l).bddBelow
  obtain ⟨c,hc⟩ := (finite_range r).bddAbove
  refine ⟨a, max 1 (c-a), z, u, zero_lt_one.trans_le (le_max_left ..), fun i =>
    (hr i).mono (ha (mem_range_self i)) ((hc (mem_range_self i)).trans ?_)⟩
  linarith only [le_max_right 1 (c-a)]

theorem windows {B y} (u : Family W A x) (t : Family W B y) (d : ℝ) :
    ∃ b h, Window Z b h A x ∧ Window Z (b+d) h B y := by
  obtain ⟨l,h,p⟩ := z.window u
  obtain ⟨m,k,q⟩ := z.window t
  refine ⟨min l (m-d), max (l+h) (m+k-d) - min l (m-d),
    p.mono (min_le_left ..) ?_, q.mono ?_ ?_⟩
  · linarith only [le_max_left (l+h) (m+k-d)]
  · linarith only [min_le_right l (m-d)]
  · linarith only [le_max_right (l+h) (m+k-d)]

variable [BackAPI] [BackLocal]

theorem host (u : Family W A x) : (fold W Z A x).host = W.H A := by
  obtain ⟨_,_,w⟩ := z.window u
  rw [w.fold_eq, out, w.target.host]

theorem mean (u : Family W A x) :
    (fold W Z A x).mean = ∑ i, (x i).mean * weights Z i := by
  obtain ⟨_,_,w⟩ := z.window u
  rw [w.fold_eq, w.mean]

end Partition
end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
