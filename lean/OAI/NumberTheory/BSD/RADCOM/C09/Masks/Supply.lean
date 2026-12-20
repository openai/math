module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.MaskService
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Pan
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Fit
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Cell
import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Absorb
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul

/-! # Supplying masks

1. Take auxiliary tapes of unit width as mesh cells, using the focus-cell lemma.
2. Find a common absorber X for the products of cell tapes.
3. Use the base tapes X * S(w), where X and S(w) are tagged apart from the cells.
4. Thus we have reel data for every mesh, every base tape. Apply the
   exact mask existence theorem at each width.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup}

private lemma tapeIso {A X : W.C.Ob} {f : W.G.Arr}
    (h : W.Isom (A * X) X f)
    {S : Kernel W G} (hS : S.Basic) :
    Nonempty (TapeIso ((S.amplify X).amplify A) (S.amplify X)) := by
  have m := h.mul (W.isom_id hS.neutral.bundle)
  rw [mul_assoc] at m
  refine ⟨⟨_, m.toIntegral, m.iso, fun P => ?_⟩⟩
  simp only [Kernel.amplify_ker]
  rw [← mul_assoc, ← full_mul, ← gen_mul,
      map_mul_cut, map_id, inf_eq_left.mpr (hS.ker_le P),
      map_full h.on.src, h.iso.epi.im, h.on.tgt]
  · rw [h.on.src]
  · rw [src_id]; exact hS.ker_le P

variable (R : Rotor W G) [R.HasTapes]

include R in
private lemma absorber [UPTheory] [W.Monster] [Coh.NSatTheory]
    (A : ℕ → W.C.Ob) (hne : ∀ n, W.Neutral (A n))
    (hr : ∀ n, W.r (A n) = 1) :
    ∃ Y : W.C.Ob, let X := Y.tag 0
      W.Neutral X ∧ W.r X = 1 ∧ ∀ n, ∃ f, W.Isom (A n * X) X f := by
  have supply (r : ℝ) (hr : 0 < r) : ∃ S : W.N.Ob, S.rk = r := by
    refine ⟨(R.tape r).obj.narrow (R.tape_normal r).neutral, ?_⟩
    rw [← W.r_widen, Ob.widen_narrow, R.tape_rank, max_eq_left hr.le]
  have := Coh.NSatTheory.sat W
  obtain ⟨U, rU, hU⟩ := Sat.absorb supply (fun n => (A n).narrow (hne n))
    (fun n => (W.r_widen _).symm.trans (hr n))
  have neu := W.neutral_widen U
  have tag := W.isom_enter neu.bundle 0
  refine ⟨U.widen, neu.of_iso (Tag.enter_on ..) (Tag.enter_iso ..),
    tag.r.symm.trans ((W.r_widen U).trans rU), fun n => ?_⟩
  obtain ⟨f, hf, hi⟩ := hU n
  have e : W.Isom (A n * U.widen) U.widen (W.η.arr f.widen) :=
    W.isom_eta ((hne _).bundle.mul neu.bundle)
      (widen_on.mpr hf) (widen_iso.mpr hi)
  exact ⟨_, (tag.comp e).comp ((W.isom_id (hne n).bundle).mul tag.inv)⟩

private def auxTape {n} (i : Spot n) : Kernel W G :=
  (R.tape 1).tag (Real.exp i.val)

private def product (n : ℕ) : W.C.Ob :=
  Finset.univ.ten fun i : Spot n => (auxTape R i).obj

variable [W.Scaled] [R.Law] [W.Monster]
variable [UPTheory] [Coh.NSatTheory] [C08.CoreTheory] [C08.SectionTheory]

private lemma supply : ∃ L : Weaver W G, (∀ w, (L.base w).Normal R) ∧
    ∀ w n, Nonempty (Reel R (L.base w) n) := by
  have k {n} (i : Spot n) : (auxTape R i).Normal R :=
    ⟨(R.tape_input 1).tag _, rfl⟩
  have width {n} (i : Spot n) : (auxTape R i).width = 1 := max_eq_left zero_le_one
  have pn (n) : W.Neutral (product R n) :=
    W.neutral_ten (fun i _ => (k i).neutral)
  have pr (n) : W.r (product R n) = 1 := by
    unfold product
    exact Finset.ten_induction (fun A => W.r A = 1)
      (fun _ _ h h' => by rw [W.r_mul, h, h', mul_one])
      W.r_one (fun i _ => (k i).rank_eq.trans (width i))
  obtain ⟨Y, nx, rx, absorb⟩ := absorber R _ pn pr
  let X := Y.tag 0
  let S w := (R.tape w).tag 0
  have s (w) : (S w).Input R := (R.tape_input w).tag 0
  have u (w) : ((S w).amplify X).ρ = 1 := congrArg₂ (· * ·) rx
    (show (S w).ρ = 1 from rfl) |>.trans (one_mul _)
  let L : Weaver W G :=
    { spool := fun w => ((S w).amplify X).obj
      ker := fun w => ((S w).amplify X).ker
      second := fun _ _ => ⊥
      maskBase := fun _ _ _ => ⊥ }
  have center (w) : ((S w).amplify X).Normal R :=
    ⟨(s w).amplify nx (rx.symm ▸ zero_lt_one), u w⟩
  have base (w) : L.base w = (S w).amplify X :=
    Kernel.ext rfl rfl rfl (u w).symm
  refine ⟨L, fun w => by rw [base]; exact center w, fun w n => ?_⟩
  rw [base]
  obtain ⟨f, hf⟩ := absorb n
  obtain ⟨iso⟩ := tapeIso hf (s w).toBasic
  have := C08.SectionTheory.scaling R
  choose prof lsc cell using
    fun i : Spot n => (k i).exists_cell (width i) (step_pos n).le
  refine ⟨{
    center := center w
    tape := auxTape R
    profile := prof
    normal := k
    apart := ?_
    separated := ?_
    basic := ((center w).amplify (pn n) ((pr n).symm ▸ zero_lt_one)).toBasic
    absorb := iso
    lsc := lsc
    cell := fun z i => cell i z }⟩
  · intro i j h
    exact tag_apart _ _ (fun e =>
      h (Subtype.ext (Int.cast_injective (Real.exp_injective e))))
  · refine Finset.ten_induction (Apart (X * (S w).obj))
      (fun _ _ => Apart.mul_right) (by simp [Apart]) ?_
    intro i _
    have ne : (0 : ℝ) ≠ Real.exp i.val := (Real.exp_pos _).ne
    exact (tag_apart _ _ ne).mul_left (tag_apart _ _ ne)

end OAI.NumberTheory.BSD.RADCOM.C09.Masks

namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks

private lemma ready
    [C08.AlgebraTheory] [C08.RectangleTheory]
    {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {L : Weaver W G}
    {R : Rotor W G} [R.Law] [R.HasTapes] (h : L.Normal R) :
    L.Ready where
  basic d w := (h.normal d w).toBasic
  algebra d w c u := (h.normal d w).diag (h.normal c u).toBasic
  clear_diag d w c u := (h.normal d w).clear_diag (h.normal c u).toInput

public theorem service
    [Sheet.UPTheory] [Coh.Pan.Theory] [Coh.NSatTheory]
    [C08.CoreTheory] [C08.SectionTheory] [C08.AlgebraTheory]
    [C08.RectangleTheory] [C08.StarTheory.{0}]
    [SoftHard.Service.{0}] :
    Weaver.MaskService where
  masks _ R _ _ _ _ _ := by
    obtain ⟨L, b, reels⟩ := supply R
    have h : L.Normal R := ⟨fun d w => ⟨(b w).tag d, rfl⟩⟩
    have := ready h
    choose m good using fun w => ideal h (fun n => (reels w n).some)
    let L' := { L with maskBase := m }
    have h' : L'.Normal R := ⟨h.normal⟩
    exact ⟨L', b, h', ready h', Ideal.install (fun w => (b w).toBasic) m good⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Masks
