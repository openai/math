module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Product
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack

/-!
# Inheritance of strong neutrality

For a tight SES, if the middle object is neutral and the
subobject has trace zero, both subobject and quotient are neutral.
Use HiddenEI at the two-leaf tree: both leaves automatically
have uncharged energy zero for every PSD test, whence the product
gives EI on each leaf by charging only there.

Repeat on any amplification.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open Energy Sheet

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
variable {b : Blocks} {v : Dims b} {c : Chart S (Form v)} {q : S.Shapes}
variable {A B D : S.F} {f g : C.Arr}

omit [C.Ab] in
public theorem Neutral.nonpos_test (h : Neutral c B) {X : Form v} (hX : 0 ≤ X)
    {x} (hx : c.Reg B x) : (c.test X).deg B x ≤ 0 := by
  have he := Form.monotone_dot hX (h.nonpos hx)
  rwa [map_zero] at he

namespace Neutral
section
variable (h : Setup c q) (hB : Neutral c B)
  (hf : (c.test 1).Tight A B f) (hg : (c.test 1).Tight B D g)
  (ex : ShortExact f g) (hd : (c.test 1).d A = 0)
include h hB


include hf in
private theorem sub_nonpos (m : f.Mono) {x} (hx : c.Reg A x) : c.deg A x ≤ 0 := by
  refine Form.le_of_dot_pd fun X hX => ?_
  have hxlaw := h.law.test hX.nonneg
  have ht := h.law.tight_of_pd Form.pd_one hf X
  rw [map_zero, ← Chart.deg_test, ← ht.deg_map_mono hxlaw m hx]
  exact hB.nonpos_test hX.nonneg (ht.map hxlaw hx)

include hf hd in
private theorem sub_total (m : f.Mono) : c.d A = 0 :=
  Form.pd_one.eq_of_le_of_dot
    (sub_nonpos h hB hf m (h.law.full hf.ok_src))
    (by rw [map_zero]; exact hd.ge)

include hf ex hd in
private theorem ker_zero {X : Form v} (hX : X.PD) :
    (c.test X).deg B g.ker = 0 := by
  rw [← ex.eq, (h.law.tight_of_pd Form.pd_one hf X).deg_im_mono
    (h.law.test hX.nonneg) ex.mono, Chart.d_test, sub_total h hB hf hd ex.mono, map_zero]


include hf hg ex hd

private theorem quot_nonpos {x} (hx : c.Reg D x) : c.deg D x ≤ 0 := by
  refine Form.le_of_dot_pd fun X hX => ?_
  have hxlaw := h.law.test hX.nonneg
  have ht := h.law.tight_of_pd Form.pd_one hg X
  have le := hB.nonpos_test hX.nonneg (ht.comap hxlaw hx)
  rw [ht.deg_comap_epi hxlaw ex.epi hx, ker_zero h hB hf ex hd hX, zero_add] at le
  rw [map_zero]
  exact le

private theorem quot_total : c.d D = 0 := by
  refine Form.ext_dot_pd fun X hX => ?_
  have e := ((h.law.tight_of_pd Form.pd_one hg X).deg_ker_epi ex.epi)
  rw [ker_zero h hB hf ex hd hX, Chart.d_test, Chart.d_test, hB.total] at e
  exact (sub_eq_zero.mp e.symm).symm

end

private theorem base (h : Setup c q) (ok : S.Ok A) : (c.lat A).EBase where
  bot := h.law.bot ok
  deg_bot := h.law.deg_bot ok
  sup := h.law.sup
  inf := h.law.inf
  supermod := h.law.supermod
  top := h.law.full ok

variable [HiddenEI]

public theorem exact (h : Setup c q) (hB : Neutral c B)
    (hf : (c.test 1).Tight A B f) (hg : (c.test 1).Tight B D g)
    (ex : ShortExact f g) (hd : (c.test 1).d A = 0) :
    Neutral c A ∧ Neutral c D := by
  have na {x} := sub_nonpos h hB hf ex.mono (x := x)
  have nd {x} := quot_nonpos h hB hf hg ex hd (x := x)
  have ta := sub_total h hB hf hd ex.mono
  have td := quot_total h hB hf hg ex hd
  let F (x : Bool) := cond x D A
  have seated (x) : (c.lat (F x)).Seated := by
    cases x
    · exact ⟨base h hf.ok_src, fun hx => na hx, ta⟩
    · exact ⟨base h hg.ok_tgt, fun hx => nd hx, td⟩
  have tree : (c.test 1).Tree B (Finset.univ.val.map F) := by
    have e : Finset.univ.val = (false ::ₘ true ::ₘ 0) := by decide
    rw [e, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    exact Chart.Tree.split hf hg ex (.single hf.ok_src) (.single hg.ok_tgt)

  have product := (HiddenEI.grade F (fun _ => h.law.test) hB.ei tree).2
    1 Form.pd_one (fun x => (seated x).small Form.pd_one.nonneg)
  have factors := Deg.Seated.of_prod seated product
  exact ⟨⟨hf.ok_src,ta,na,factors false⟩, ⟨hg.ok_tgt,td,nd,factors true⟩⟩

public theorem of_mono (h : Setup c q) (hB : Neutral c B)
    (hf : (c.test 1).Tight A B f) (m : f.Mono) (hd : (c.test 1).d A = 0) :
    Neutral c A := by
  have im := hf.im (h.law.test Form.pd_one.nonneg)
  have hg := (h.full Form.pd_one.nonneg).proj im
  suffices ShortExact f ((S.η B).proj f.im) from (exact h hB hf hg this hd).1
  refine ⟨⟨hf.on.tgt.trans hg.on.src.symm, ?_⟩, m, ?_⟩
  · rw [Ob.ker_proj (h.law.le im)]
  · exact Ob.epi_proj ..


public theorem of_isom (h : Setup c q) (hB : Neutral c B)
    (hf : (c.test 1).Isom A B f) : Neutral c A := by
  apply of_mono h hB hf.toTight hf.iso.mono
  rw [← hf.d_eq (h.law.test Form.pd_one.nonneg), Chart.d_test, hB.total, map_zero]

end Neutral

namespace Strong

omit [C.Complete] in
private theorem exists_amp (h : Setup c q) (ok : S.Ok A)
    (ι : Type) [Fintype ι] :
    ∃ (s : C.Stack ι) (A' : S.F), (c.test 1).Stable s (fun _ => A) A' :=
  ⟨stack fun _ => S.η A, _, (h.full Form.pd_one.nonneg).amp
    (h.law.test Form.pd_one.nonneg) ok (fun _ => rfl)⟩

variable [HiddenEI]

section
variable (h : Setup c q) (hB : Strong c B)
  (hf : (c.test 1).Tight A B f) (hg : (c.test 1).Tight B D g)
  (ex : ShortExact f g) (hd : (c.test 1).d A = 0)
include h hB hf hg ex hd

private theorem exact_amp {ι : Type} [Fintype ι] {s u : C.Stack ι} {A' D'}
    (hs : (c.test 1).Stable s (fun _ => A) A') (hu : (c.test 1).Stable u (fun _ => D) D') :
    Neutral c A' ∧ Neutral c D' := by
  obtain ⟨t, _, ht⟩ := exists_amp h hB.ok ι
  have l := h.law.test Form.pd_one.nonneg
  refine Neutral.exact h (hB.amp ht)
    (hs.tight_diag l ht (fun _ => hf))
    (ht.tight_diag l hu (fun _ => hg)) ?_ ?_
  · refine (s.shortExact_diag_iff t u (fun i => ?_) (fun i => ?_)).mpr (fun _ => ex)
    · rw [hs.part, ht.part]
      exact hf.on
    · rw [ht.part, hu.part]
      exact hg.on
  · rw [hs.d_eq l]
    simp [hd]

public theorem exact : Strong c A ∧ Strong c D := by
  obtain ⟨ha, hd'⟩ := Neutral.exact h hB.toNeutral hf hg ex hd
  refine ⟨⟨ha, ?_⟩, ⟨hd', ?_⟩⟩
  · intro ι _ _ _ hs
    obtain ⟨_, _, hu⟩ := exists_amp h hd'.ok ι
    exact (exact_amp h hB hf hg ex hd hs hu).1
  · intro ι _ _ _ hu
    obtain ⟨_, _, hs⟩ := exists_amp h ha.ok ι
    exact (exact_amp h hB hf hg ex hd hs hu).2

end

public theorem sub (h : Setup c q) (hA : Strong c A)
    {x} (hx : c.Reg A x) (hd : c.deg A x = 0) :
    Strong c (q.sub A x) ∧ Strong c (q.quot A x) := by
  have fq := h.full Form.pd_one.nonneg
  have hf := fq.incl hx
  have ex := (S.η A).shortExact x
  apply exact h hA hf (fq.proj hx) ex
  rw [← hf.deg_im_mono (h.law.test Form.pd_one.nonneg) ex.mono,
    Ob.im_incl (h.law.le hx), Chart.deg_test, hd, map_zero]

end Strong
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
