module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Rays
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Linearity
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Doubling
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Row
import OAI.NumberTheory.BSD.RADCOM.Pencil.Values
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-! # Changing curve: quotient family -/

set_option linter.unusedSectionVars false


noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk.Travel

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {y : Desk T W} (l : y.Travel)
variable {u : HMat ℕ} {f g : T.A}

open Sheet

lemma plus_D (hu : u ∈ l.P.dom) : u + l.D ∈ l.P.dom :=
  l.sound.add_step hu l.step_on l.step

lemma shift_sub : l.P.dom ⊆ (l.P.shift l.D).dom :=
  fun _ hu => ⟨l.sound.width hu, l.plus_D hu⟩

def B := (l.P.shift l.D).over l.P.dom

lemma B_sound : l.B.Sound W.Bundle :=
  (l.sound.shift l.step_width).over l.shift_sub l.sound.toDomain l.sound.nonempty

def inc (f : T.A) (u : HMat ℕ) := l.P.map u (u+l.D) f

def cut (f : T.A) (u : HMat ℕ) := (l.inc f u).im

def J (f : T.A) := l.B.quot (l.cut f)

def π (f : T.A) := l.B.proj (l.cut f)

variable (p : T.Pencil l.D f g)
include p

lemma inc_hom : l.P.HomOn l.B (l.inc f) l.P.dom :=
  (l.sound.homOn_map (fun _ h => ⟨h,l.shift_sub h⟩) p.left).over _ _

lemma inc_mono (hu : u ∈ l.P.dom) : (l.inc f u).Mono := by
  apply (l.sound.all hu).mono ((l.inc_hom p).on hu).src
  have h : (l.P.push W.η).IsLocal (Length.loc W.G) := fun _ _ => trivial
  refine (l.sound.fine.pushT W.η).mono_map h l.step_on l.step p hu ?_
  intro ε he
  obtain ⟨v,hv,c,t,_,le⟩ := l.cofinal (l.sound.width hu).on
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn he
  have hp : 0 < q := by exact_mod_cast hq
  exact ⟨_, l.mem hv c hp, (l.ray_r hv c hp).trans_lt lt,
    t-q, le.trans (by rw [point, point, add_assoc, ← add_smul, add_sub_cancel])⟩

lemma flat : l.B.FlatCut (l.cut f) :=
  (l.inc_hom p).flatCut_im_of_mono (fun _ hu => l.inc_mono p hu)
    l.sound.ex l.B_sound.lex (Set.Subset.refl _)

lemma J_fine : (l.J f).Fine :=
  ⟨(l.flat p).quot l.B_sound.ex,
    l.B_sound.linear.quot (l.flat p).toStable,
    l.sound.nonempty⟩

lemma π_hom : (l.P.shift l.D).HomOn (l.J f) (l.π f) l.P.dom :=
  (l.flat p).proj.over _ _

lemma ses (hu : u ∈ l.P.dom) : ShortExact (l.inc f u) (l.π f u) :=
  ⟨⟨((l.inc_hom p).on hu).tgt.trans ((l.π_hom p).on hu).src.symm,
    ((l.flat p).ker_proj hu).symm⟩, l.inc_mono p hu, l.B.epi_proj _ _⟩

lemma J_ray (hu : u ∈ l.F.dom) (c) {t} (ht : 0 < t) :
    W.Semi ((l.J f).obj (l.point u c t)) (l.F.delta u) ∧
    W.r ((l.J f).obj (l.point u c t)) = 1 := by
  have m := l.mem hu c ht
  have i := l.inc_mono p m
  have s := ((l.inc_hom p).on m).src
  have r : OAI.NumberTheory.HeckeWeil.AR.len (W.η.cut (l.cut f (l.point u c t))) = t := by
    rw [cut, W.η.cut_imT, Arr.len_im, (W.η.mono_arrT i).len_eq, W.η.src_arr, s]
    exact l.ray_r hu c ht
  have b : W.Semi (l.B.obj (l.point u c t)) (l.F.delta u) := by
    change W.Semi (l.P.obj _) _
    rw [l.shift_point]
    exact l.ray_semi hu c (by positivity)
  have v : l.cut f (l.point u c t) ≤ (l.B.obj (l.point u c t)).full :=
    (l.flat p).le m
  constructor
  · apply (b.quot_iff v).mpr
    rw [r, cut, W.d_im s i, l.ray_d hu c ht, mul_comm]
  · change W.r ((l.B.obj _).quot _) = _
    rw [W.r_quot v, r]
    change W.r (l.P.obj _) - _ = _
    rw [l.shift_point, l.ray_r hu c (by positivity), Rat.cast_add, Rat.cast_one]
    ring

lemma J_f_zero (hu : u ∈ l.P.dom) {x} (hx : x ∈ ((l.J f).obj u).full) :
    ((l.J f).map u (u+l.D) f) x = 0 := by
  rw [← ((l.π_hom p).on hu).tgt] at hx
  obtain ⟨z,_,rfl⟩ := Arr.epi_iff.mp (l.ses p hu).epi hx
  rw [(l.π_hom p).natural_apply hu (l.plus_D hu) (by simpa using p.left)]
  exact (l.ses p (l.plus_D hu)).apply_apply _

lemma J_g_iso (hu : u ∈ l.P.dom) : ((l.J f).map u (u+l.D) g).Iso := by
  have a := (l.J_fine p).lexAt hu l.step_on l.step p
  constructor
  · rw [Arr.mono_iff, Pen.src_map]
    exact fun _ hx => a.eq_zero hx (l.J_f_zero p hu hx)
  · rw [Arr.epi_iff, Pen.tgt_map, Pen.src_map]
    intro x hx
    obtain ⟨z,hz,_,eq⟩ := a.lift (Cut.zero_mem _) hx (by
      rw [map_zero, l.J_f_zero p (l.plus_D hu) hx])
    exact ⟨z,hz,eq⟩

omit p in
def G (f : T.A) := (l.J f).fill

lemma G_lex : (l.G f).Lex := (l.J_fine p).lex.rawLex.fill_lex

lemma agree : (l.G f).EqOn (l.J f) l.P.dom := (l.J_fine p).lex.rawLex.fill_eqOn

lemma G_shift : (l.G f).IsoOn ((l.G f).shift l.D)
    (fun u => (l.G f).map u (u+l.D) g) (l.G f).dom := by
  have h := l.G_lex p
  have hd : (l.G f).dom ⊆ (l.G f).dom ∩ ((l.G f).shift l.D).dom :=
    fun _ hu => ⟨hu, h.width hu, h.add_step hu l.step_on l.step⟩
  apply (h.homOn_map hd p.right).iso_of_high h (h.shift _) hd h.toDomain
  intro u hu
  obtain ⟨v,hv,c,t,ht,le⟩ := l.cofinal (h.width hu).on
  have m := l.mem hv c ht
  refine ⟨_, l.sound.width m, le, ?_⟩
  rw [(l.agree p).map m (l.plus_D m) (by simpa using p.right)]
  exact l.J_g_iso p m

lemma G_ex : (l.G f).Ex where
  toLex := l.G_lex p
  epi {u d s t} hu ho hd hp := by
    have h := l.G_lex p
    obtain ⟨n,hn⟩ := l.enter (h.width hu)
    induction n generalizing u with
    | zero =>
      rw [zero_smul, add_zero] at hn
      have m := l.sound.add_step hn ho hd
      rw [(l.agree p).row m (l.sound.add_step m ho hd) hp]
      exact (l.J_fine p).epi hn ho hd hp
    | succ n ih =>
      have m := h.add_step hu ho hd
      rw [(l.G_shift p).row_epi m (h.add_step m ho hd) hp, Pen.shift, Pen.slice_row]
      apply ih (h.add_step hu l.step_on l.step)
      rwa [succ_nsmul', ← add_assoc] at hn

lemma G_family : (l.G f).Family where
  toEx := l.G_ex p
  toLinear := (l.J_fine p).lex.rawLex.fill_linear
    (l.J_fine p).linear l.sound.nonempty
  dom := rfl
  bun := by
    apply (l.G_lex p).all_of_cofinal y.good.tuned_bundle.toKClosed
      (D := {u | u ∈ (l.G f).dom ∧ W.Bundle ((l.G f).obj u)})
      (fun _ h => h.1) _ (fun _ h => h.2)
    intro u hu
    obtain ⟨v,hv,c,t,ht,le⟩ := l.cofinal hu.on
    have m := l.mem hv c ht
    have w := l.sound.width m
    refine ⟨_, ⟨w,?_⟩, w, le⟩
    rw [(l.agree p).obj m]
    exact (l.J_ray p hv c ht).1.bundle

lemma G_based : (l.G f).Based := by
  have h := l.G_family p
  have m := l.mem l.based.zero_mem 0 zero_lt_one
  obtain ⟨n,r⟩ := l.J_ray p l.based.zero_mem 0 zero_lt_one
  rw [← (l.agree p).obj m] at n r
  refine ⟨h, (h.r (l.sound.width m)).symm.trans r, ?_⟩
  rw [map_zero, ← l.D_point] at n
  have nn : W.Neutral (((l.G f).shift l.D).obj 0) := by
    change W.Neutral ((l.G f).obj _)
    rw [zero_add]; exact n
  have i := (l.G_shift p).symm
  exact nn.of_iso (i.on h.zero_mem) (i.isIso h.zero_mem)

public lemma coker : ∃ G : Pen T W.C, G.Based ∧ G.CokerOf l.P l.D f := by
  refine ⟨_, l.G_based p, rfl, p.left, l.sound.subset_all, l.plus_D, l.π f,
    ⟨?_,?_⟩, fun _ hu => l.ses p hu⟩
  · intro _ hu
    rw [(l.agree p).obj hu]; exact (l.π_hom p).on hu
  · intro _ _ _ hu hv hs
    rw [(l.agree p).map hu hv hs]
    exact (l.π_hom p).natural hu hv hs

end OAI.NumberTheory.BSD.RADCOM.C12.Desk.Travel
