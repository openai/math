module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Growth
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Transport of splitters

Functoriality was among frames on a fixed cloud. Here we compare
splitters (and implicitly slopes) in different clouds or after tensoring
with spectator. This uses the growth characterization.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology
variable {T : Tower} {C : Sheet} {F G : Frame T C} {Ω : Set Pos}
  {X : HMat ℕ → C.Cut} {u : HMat ℕ} {U V : C.Cut} {f : C.Arr}

variable {c : Set ℕ} {v w : HMat ℕ} {p q : Finset Pos} {n : ℕ} {t : ℝ}


section

variable [T.Laws] [C.Linear KB] [C.Length] {g : Equiv.Perm ℕ} {Ω' : Set Pos}

lemma Repetition.recopy (h : Repetition T C Ω u n p v)
    (hm : Set.MapsTo (Pos.recopy g) Ω Ω') :
    Repetition T C Ω' (u.ren (recopyAxes g)) n (p.image (Pos.recopy g)) (v.ren (recopyAxes g)) := by
  induction h with
  | zero =>
    simp only [Finset.image_empty, HMat.ren_zero]
    exact .zero
  | cons _ hp hok hd he ih =>
    rw [Finset.image_union, HMat.ren_add]
    exact ih.cons (recopy_image_sub hm hp) (hok.recopy g)
      ((Finset.disjoint_image (Pos.recopy_injective g.injective)).mpr hd)
      (fun _ hf => he _ (hf.recopy hm))

end

variable [C.Linear KB] [C.Length] {c' : Set ℕ}

/-- Abstract reindexing/spectator interface. -/
structure Transition (T : Tower) (C : Sheet) [C.Linear KB] [C.Length]
    (c c' : Set ℕ) where
  trans : Frame T C → Frame T C
  width : HMat ℕ → HMat ℕ
  post : C.Arr → C.Arr
  k : NNReal
  zero : width 0 = 0
  good {z} : Good (cloud c') z → Good (cloud c) (width z)
  rep {m} {r} {y z} : Repetition T C (cloud c') y m r z →
    ∃ r', Repetition T C (cloud c) (width y) m r' (width z)
  ready {H} : H.Ready (cloud c) → (trans H).Ready (cloud c')
  rank (H z) : (trans H).r z = k * H.r (width z)
  ent {H K h} : H.Ent (cloud c) K h → (trans H).Ent (cloud c') (trans K) (post h)
  len_post (h) : OAI.NumberTheory.HeckeWeil.AR.len (post h) = k * OAI.NumberTheory.HeckeWeil.AR.len h
  idem {B h} : h.Proj B → post h ⊚ post h = post h
  exact' {g h} : Exact g h → Exact (post g) (post h)

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Tensor] [C.Complete] [Laws T C]

namespace Transition

variable (t' : Transition T C c c') (hf : F.Ready (cloud c)) (hu : Good (cloud c') u)
include hf hu

private lemma vanish (hv : F.high (cloud c) (t'.width u) t = ⊥) :
    (t'.trans F).high (cloud c') u t = (⊥ : C.Cut) := by
  have hg := t'.ready hf
  rcases lt_or_ge t 0 with ht|ht
  · rw [hg.high_of_neg hu ht, ← Cut.len_eq_zero]
    rw [hf.high_of_neg (t'.good hu) ht, ← Cut.len_eq_zero] at hv
    change F.r 0 = 0 at hv
    change (t'.trans F).r 0 = 0
    rw [t'.rank, t'.zero, hv, mul_zero]
  rw [hg.high_bot_iff hu ht]
  obtain ⟨K,hK⟩ := hf.slow_of_high_bot (t'.good hu) ht hv
  refine ⟨t'.k * K, fun _ _ _ hr => ?_⟩
  obtain ⟨_,hr'⟩ := t'.rep hr
  rw [t'.rank, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hK hr') t'.k.coe_nonneg

private lemma high_le (s) :
    (t'.trans F).high (cloud c') u s ≤
      (t'.post (F.splitter (cloud c) (t'.width u) s)).im := by
  obtain ⟨Z,hz,h0⟩ := hf.high_lifts (t'.good hu) s
  have hq := hz.quot hf
  have hv := hz.proj.ent.high_eq_bot_of_ker hf hq (t'.good hu)
    (Ob.epi_proj ..) ((hz.ker_proj .zero).trans h0)
  have he : Exact (F.splitter (cloud c) (t'.width u) s) (F.proj Z 0) := by
    have hp := hf.projector (t'.good hu) s
    exact ⟨hp.tgt.trans hz.proj.ent.on.src.symm,
      hp.im.trans ((hz.ker_proj .zero).trans h0).symm⟩
  have h := t'.ent hz.proj.ent
  have hle := h.map_high (t'.ready hf) (t'.ready hq) hu s
  rw [t'.vanish hq hu hv, Arr.map_le_iff_le_comap (by
      rw [h.on.src]; exact ((t'.ready hf).high_lifts hu s).le),
    Arr.comap_bot] at hle
  exact hle.trans_eq (t'.exact' he).eq.symm

private lemma tail (s) :
    (t'.k • F.slope (cloud c) (t'.width u)).μ.real (Set.Ioi s) =
      len (t'.post (F.splitter (cloud c) (t'.width u) s)).im := by
  rw [Arr.len_im, t'.len_post, ← Arr.len_im, (hf.projector (t'.good hu) s).im,
    ← hf.slope_tail (t'.good hu)]
  simp [Measure.real]

private lemma slope_eq :
    (t'.trans F).slope (cloud c') u = t'.k • F.slope (cloud c) (t'.width u) := by
  have hg := t'.ready hf
  apply SLaw.TailLE.eq
  · rw [SLaw.tailLE_iff_Ioi]
    intro s
    rw [hg.slope_tail hu, t'.tail hf hu]
    exact len_mono (t'.high_le hf hu s)
  · rw [hg.slope_mass hu, SLaw.mass_smul, hf.slope_mass (t'.good hu), t'.rank, t'.zero]
  · rw [hg.slope_moment hu, SLaw.moment_smul, hf.slope_moment (t'.good hu), t'.rank]

lemma splitter_eq (s) :
    (t'.trans F).splitter (cloud c') u s = t'.post (F.splitter (cloud c) (t'.width u) s) := by
  have hg := t'.ready hf
  have hp := hg.projector hu s
  have he : (t'.post (F.splitter (cloud c) (t'.width u) s)).im =
      (t'.trans F).high (cloud c') u s := by
    by_contra h
    have hlt := strictMono_len (lt_of_le_of_ne (t'.high_le hf hu s) (Ne.symm h))
    rw [← hg.slope_tail hu, t'.slope_eq hf hu, t'.tail hf hu] at hlt
    exact lt_irrefl _ hlt
  have h := t'.ent (hf.ent_splitter (t'.good hu) s)
  have hp' : Arr.ProjOn _ _ _ :=
    ⟨⟨h.on,t'.idem (hf.projector (t'.good hu) s).toProj⟩, he⟩
  exact (hp'.absorb hp le_rfl).symm.trans
    ((h.splitter_comm hg hg hu s).trans (hp.absorb hp' le_rfl))

end Transition

namespace Ready

lemma splitter_mono (hf : F.Ready (cloud c)) (h : cloud c' ⊆ cloud c)
    (hu : Good (cloud c') u) (s) :
    F.splitter (cloud c') u s = F.splitter (cloud c) u s := by
  let t : Transition T C c c' := {
    trans := id
    width := id
    post := id
    k := 1
    zero := rfl
    good := fun hw => hw.mono h
    rep := fun hr => ⟨_,hr.mono h⟩
    ready := fun hw => hw.mono h
    rank := by simp
    ent := fun hw => hw.mono h
    len_post := by simp
    idem := fun hw => hw.idem
    exact' := fun hw => hw
  }
  exact t.splitter_eq hf hu s

lemma splitter_recopy (hf : F.Ready (cloud c)) {g : Equiv.Perm ℕ}
    (hm : Set.MapsTo (Pos.recopy g) (cloud c') (cloud c))
    (hu : Good (cloud c') u) (s) :
    (F.recopy g).splitter (cloud c') u s =
      F.splitter (cloud c) (u.ren (recopyAxes g)) s := by
  let t : Transition T C c c' := {
    trans := (·.recopy g)
    width := (·.ren (recopyAxes g))
    post := id
    k := 1
    zero := by simp
    good := fun hw => hw.recopy hm
    rep := fun hr => ⟨_,hr.recopy hm⟩
    ready := fun hw => hw.recopy hm
    rank := by simp [r]
    ent := fun hw => hw.recopy hm
    len_post := by simp
    idem := fun hw => hw.idem
    exact' := fun hw => hw
  }
  exact t.splitter_eq hf hu s

lemma splitter_tensor [C.Rectangle] [C.Biexact] [C.ProductLength]
    (hf : F.Ready (cloud c)) (hu : Good (cloud c) u) (s) (B) :
    (F.tensor B).splitter (cloud c) u s = F.splitter (cloud c) u s * B.id := by
  let t : Transition T C c c := {
    trans := (·.tensor B)
    width := id
    post := (· * B.id)
    k := ⟨B.rk, B.rk_nonneg⟩
    zero := rfl
    good := fun hw => hw
    rep := fun hr => ⟨_,hr⟩
    ready := fun hw => hw.tensor _
    rank := by intro H z; exact (Ob.rk_mul _ _).trans (mul_comm _ _)
    ent := fun hw => hw.tensor (by simp)
    len_post := by intro g; rw [Arr.len_mul, Ob.len_id, mul_comm]; rfl
    idem := fun hp => by
      rw [← Tensor.comp_mul_comp (by rw [hp.src,hp.tgt]) (by simp), hp.idem]
      simp
    exact' := fun hw => hw.mul_id B
  }
  exact t.splitter_eq hf hu s

end Ready
end OAI.NumberTheory.BSD.RADCOM.SF.Frame
