module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Transport
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Wire
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Preserving books under strong maps and trims
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData.KeepProof

open OAI.NumberTheory.HeckeWeil AR Information Sheet

variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)

variable {A : W.C.Ob} {B : V.C.Ob}

lemma power (e : F.c.ob A = B) (n : ℕ) :
    F.c.ob (A ^ n) = B ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, F.c.ob_one]
  | succ n ih => rw [pow_succ, F.c.ob_mulT, ih, e, pow_succ]

lemma full (e : F.c.ob A = B) :
    F.g.cut (W.η.ob A).full = (V.η.ob B).full := by
  rw [← e, F.eta_ob, F.g.cut_fullT]

def send (A : W.C.Ob) (B : V.C.Ob) : (W.η.ob A).Flag → (V.η.ob B).Flag :=
  fun x => (V.η.ob B).ofCuts fun t => F.g.cut (x.atCut t)

lemma via (e : F.c.ob A = B) : ViaEmbed 1 F.g.cut (send F A B) := by
  unfold send
  rw [← e, F.eta_ob]
  exact Map.via_flag (F.g.dom_all _)

lemma displ_send (e : F.c.ob A = B) (x y) :
    displ (send F A B x) (send F A B y) = displ x y := by
  rw [(via F e).displ_map, ENNReal.ofReal_one, one_smul]

lemma map_cut (e : F.c.ob A = B) (x y) {g} (on : g :ₒ A ⟶ A) (t : ℝ) :
    (V.η.arr (F.c.arr g)).map ((send F A B x).atCut t) = (send F A B y).atCut t ↔
      (W.η.arr g).map (x.atCut t) = y.atCut t := by
  have h : W.η.arr g :ₒ W.η.ob A ⟶ W.η.ob A := by wt
  have hs : x.atCut t ≤ (W.η.arr g).src.full := by rw [h.src]; exact x.atCut_le t
  rw [(via F e).cut, (via F e).cut, F.eta_arr, ← F.g.cut_mapT hs]
  refine F.g.cut_injT ?_ (y.atCut_le t)
  exact (Arr.map_le_full ..).trans (by rw [h.tgt])

lemma pad_cut {n m k : ℕ} (h : n + m = k) (e : F.c.ob A = B) (x y) (t : ℝ) :
    (send F (A^k) (B^k) x).atCut t =
        (send F (A^n) (B^n) y).atCut t * (V.η.ob (B^m)).full ↔
      x.atCut t = y.atCut t * (W.η.ob (A^m)).full := by
  rw [(via F (power F e k)).cut, (via F (power F e n)).cut,
    ← full F (power F e m), ← F.g.cut_mul]
  refine F.g.cut_injT (x.atCut_le t) ?_
  rw [← h, pow_add, W.η.ob_mulT, Ob.full_mul]
  exact mul_le_mul' (y.atCut_le t) le_rfl

lemma clear (e : F.c.ob A = B) (x) (h : W.BookClear A x) :
    V.BookClear B (send F A B x) := by
  intro t
  rw [(via F e).cut, ← e]
  exact ⟨F.reg (h t).1, (F.deg (h t).1).trans (h t).2⟩

include F

lemma strong (h : W.Bookable) : V.Bookable := by
  obtain ⟨b⟩ := h
  have p := power (A := b.bit) F rfl
  refine ⟨{
    bit := F.c.ob b.bit
    neutral := F.neutral b.neutral
    rank := (F.r _).trans b.rank
    perm g := F.c.arr (b.perm g)
    perm_on g := by rw [← p]; have := b.perm_on g; wt
    perm_iso g := by have := b.perm_iso g; wt
    perm_refl n := by rw [b.perm_refl, F.c.arr_idT, p]
    perm_trans g f := by
      rw [b.perm_trans, F.c.arr_compT]
      exact (b.perm_on g).tgt.trans (b.perm_on f).src.symm
    perm_par h g f := by rw [b.perm_par, F.c.arr_mulT]
    perm_swap h h' := by rw [b.perm_swap, F.c.arr_swapT, p, p]
    page n := (b.page n).map _ (via F (p n)).map_zero (via F (p n)).dist_map
      (fun x y _ law => (displ_send F (p n) x y).trans law) (clear F (p n))
    perm_read g _ hf t := (map_cut F (p _) _ _ (b.perm_on g) t).mpr (b.perm_read g hf t)
    read_pad h _ hf t := (pad_cut F h rfl _ _ t).mpr (b.read_pad h hf t)
  }⟩

variable [W.Dense] [W.Trimmed] [F.Trim]

lemma reflect_clear (e : F.c.ob A = B) (y) (hy : V.BookClear B y) :
    ∃ x, W.BookClear A x ∧ send F A B x = y := by
  subst B
  have v := via (A := A) F rfl
  -- Each regular cut lifts. As Strong.liftReg in Hub.Trim.API:
  have lift (t : ℝ) :
      ∃ U, W.Reg A U ∧ F.g.cut U = y.atCut t := by
    obtain ⟨X,hX,eq⟩ := (hy t).1.lift
    obtain ⟨Y,hY,rfl⟩ := F.c.cut_surjT hX
    exact ⟨_, (F.bundle_iff.mp (hy t).1.bundle).reg_of_eq hY rfl,
      (F.eta_cut Y).symm.trans eq⟩
  have h : y ∈ Set.range (send F A _) := by
    rw [v.function_eq, v.embed.mem_range_pushF zero_lt_one]
    intro t
    obtain ⟨U,r,eq⟩ := lift t
    exact ⟨⟨U,r.le⟩, Subtype.ext eq⟩
  obtain ⟨x,hx⟩ := h
  refine ⟨x, fun t => ?_, hx⟩
  obtain ⟨U,r,eq⟩ := lift t
  have : x.atCut t = U := (F.g.cut_injT (x.atCut_le t) r.le).mp
    (by rw [eq, ← v.cut x, hx])
  rw [this, ← F.deg r, eq]
  exact ⟨r, (hy t).2⟩

lemma trim (h : V.Bookable) : W.Bookable := by
  obtain ⟨b⟩ := h
  obtain ⟨A,e⟩ := Coh.Strong.Trim.surj (F := F) b.bit
  have p := power F e
  choose perm on act using fun (n : ℕ) (g : Equiv.Perm (Wire n)) =>
    F.c.arr_surjT (show b.perm g :ₒ F.c.ob (A^n) ⟶ F.c.ob (A^n) by
      rw [p]; exact b.perm_on g)
  choose page read using fun n => (b.page n).reflect _ (via F (p n)).map_zero
    (via F (p n)).dist_map (displ_send F (p n)) (reflect_clear F (p n))
  refine ⟨{
    bit := A
    neutral := F.neutral_iff.mp (by rw [e]; exact b.neutral)
    rank := by rw [← F.r, e, b.rank]
    perm g := perm _ g
    perm_on g := on _ g
    perm_iso g := (F.c.iso_arr_iffT _).mp (by rw [act]; exact b.perm_iso g)
    perm_refl := ?_
    perm_trans := ?_
    perm_par := ?_
    perm_swap := ?_
    page := page
    perm_read := ?_
    read_pad := ?_
  }⟩
  · intro n
    apply (F.c.arr_injT (by wt)).mp
    rw [act, b.perm_refl, F.c.arr_idT, p]
  · intro n g f
    apply (F.c.arr_injT (by wt)).mp
    rwₒ [act, b.perm_trans, F.c.arr_compT, act, act]
  · intro n m k h g f
    have : A^n * A^m = A^k := by rw [← pow_add, h]
    apply (F.c.arr_injT (by wt)).mp
    rw [act, b.perm_par, F.c.arr_mulT, act, act]
  · intro n m k h h'
    have l : A^n * A^m = A^k := by rw [← pow_add, h]
    have r : A^m * A^n = A^k := by rw [← pow_add, h']
    apply (F.c.arr_injT (by wt)).mp
    rw [act, b.perm_swap, F.c.arr_swapT, p, p]
  · intro n α g f hf t
    apply (map_cut F (p n) _ _ (on n g) t).mp
    have hg : Uniform (f ∘ g) := hf.comp (uniform_equiv _)
    rw [act, read n hf, read n hg, b.perm_read g hf]
  · intro n m k α h f hf t
    apply (pad_cut F h e _ _ t).mp
    rw [read k (Wire.uniform_pad h hf), read n hf, b.read_pad h hf]

end OAI.NumberTheory.BSD.RADCOM.BookData.KeepProof

namespace OAI.NumberTheory.BSD.RADCOM.BookData

public theorem keep : Keep where
  strong := KeepProof.strong
  trim F _ h := KeepProof.trim F h

end OAI.NumberTheory.BSD.RADCOM.BookData
