module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Stable
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Threading tape cuts to slots

A thread at box B is a stable strand of slot cuts together with the
corresponding tape cuts (specified only eventually on the width tail).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Coh Arr OAI.NumberTheory.HeckeWeil.AR Filter

section
variable {C : Sheet} [C.Length] {A B : C.Ob} {f : C.Arr} {x y : C.Cut}

lemma Arr.On.codim_comap (ha : f :ₒ A ⟶ B) (e : f.Epi) (hy : y ≤ B.full) :
    A.codim (f.comap y) = B.codim y := by
  rw [← ha.src, ← ha.tgt]
  apply Ob.codim_comap_epi e
  exact ha.tgt.symm ▸ hy

lemma Arr.On.codim_map (ha : f :ₒ A ⟶ B) (e : f.Epi) (lo : f.ker ≤ x) (hi : x ≤ A.full) :
    B.codim (f.map x) = A.codim x := by
  rw [← ha.codim_comap e (by wt), comap_map_of_le lo (by wt)]

lemma Ob.eq_of_codim [C.Ranked] (le : x ≤ y) (c : A.codim x = A.codim y) : x = y := by
  unfold Ob.codim at c
  apply eq_of_len le
  linarith
end

namespace Table

variable {W : Coh}

/-- A thread connects a strand to tape cuts. -/
structure Thread (F : W.C.RF) (Ps : GoodSet) (B : Box) (x X : ℝ → W.G.Cut) :
    Prop extends (F.slot B).Stable Ps x where
  pull : ∀ᶠ w in atTop, (W.η.arr (F.eval B w)).comap (x w) = X w

/-- Strand recovering tape cuts when possible. -/
def strand (F : W.C.RF) (Ps : GoodSet) (B : Box) (X : ℝ → W.G.Cut) :
    ℝ → W.G.Cut :=
  open scoped Classical in
  if h : ∃ x, F.Thread Ps B x X then h.choose else fun _ => ⊥

attribute [local wt_fwd] Thread.toStable

variable [W.Here] {F : W.C.RF} {Ps : GoodSet} {B : Box}
  {x X y Y : ℝ → W.G.Cut}

namespace IsRF

variable (h : F.IsRF Ps)
include h


lemma strand_thread
    (lo : ∀ᶠ w in atTop, F.evalKer B w ≤ X w)
    (reg : ∀ᶠ w in atTop, W.Reg (F.T w) (X w))
    {r : ℝ} (c : ∀ᶠ w in atTop, (W.η.ob (F.T w)).codim (X w) = r)
    (rad : ∀ᶠ u in atTop, ∀ p ∈ Ps, ∀ v ≥ u,
      (W.η.arr (F.tape.rad p u v)).map (X u) ≤ X v) :
    F.Thread Ps B (F.strand Ps B X) X := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp <|
    lo.and (reg.and (c.and (rad.and (h.eventually_epi_eval B))))
  let y (w : ℝ) := (W.η.arr (F.eval B w)).map (X w)
  have ry (w : ℝ) (hw : b ≤ w) : W.Reg (F.S B w) (y w) :=
    (hb w hw).2.1.map (h.bundle_S ..) (h.valid.eval ..)
  have cy (w : ℝ) (hw : b ≤ w) : (W.η.ob (F.S B w)).codim (y w) = r :=
    ((W.η.arr_on (h.valid.eval ..)).codim_map (hb w hw).2.2.2.2 (hb w hw).1
      (hb w hw).2.1.le).trans (hb w hw).2.2.1
  obtain ⟨z, sz, ez⟩ := (h.flow B).extend_stable ry (by
    intro p hp u hu v huv
    have iso := ((h.flow B).isogeny hp huv).generic
    apply Ob.eq_of_codim (A := W.η.ob (F.S B v))
    · unfold y
      rwₒ [← map_comp, ← W.η.arr_compT, ← (h.eval_hom B).rad, W.η.arr_compT, map_comp]
      exact map_mono _ ((hb u hu).2.2.2.1 _ hp _ huv)
    · rw [(W.η.arr_on ((h.valid.slot _).rad ..)).codim_map iso.epi
            (iso.mono.ker.trans_le bot_le) (ry u hu).le, cy u hu, cy v (hu.trans huv)])
  have ex : ∃ z, F.Thread Ps B z X := by
    refine ⟨z, sz, ?_⟩
    filter_upwards [eventually_ge_atTop b] with w hw
    have rx := (hb w hw).2.1
    rw [ez w hw]
    exact comap_map_of_le (hb w hw).1 (by wt)
  rw [strand, dite_eq_left ex]
  exact ex.choose_spec

lemma thread_bot (B : Box) : F.Thread Ps B (fun _ => ⊥) (F.evalKer B) where
  toStable := (h.flow B).stable_bot
  pull := Eventually.of_forall fun _ => comap_bot _

lemma thread_full (B : Box) :
    F.Thread Ps B (fun w => (W.η.ob (F.S B w)).full) (fun w => (W.η.ob (F.T w)).full) where
  toStable := (h.flow B).stable_full
  pull := Eventually.of_forall fun _ => by rwₒ [comap_full]; wt

end IsRF

namespace Thread

variable (hx : F.Thread Ps B x X) (h : F.IsRF Ps)
include hx h

lemma inf (hy : F.Thread Ps B y Y) :
    F.Thread Ps B (fun w => x w ⊓ y w) (fun w => X w ⊓ Y w) where
  toStable := (h.flow B).stable_inf hx.toStable hy.toStable
  pull := by
    filter_upwards [hx.pull, hy.pull] with w ex ey
    rw [Arr.comap_inf, ex, ey]

lemma sup (hy : F.Thread Ps B y Y) :
    F.Thread Ps B (fun w => x w ⊔ y w) (fun w => X w ⊔ Y w) where
  toStable := (h.flow B).stable_sup hx.toStable hy.toStable
  pull := by
    filter_upwards [h.eventually_epi_eval B, hx.pull, hy.pull] with w e ex ey
    rwₒ [e.comap_sup, ex, ey]

lemma le (hy : F.Thread Ps B y Y) (hle : ∀ᶠ w in atTop, X w ≤ Y w) : x ≤ y := by
  obtain ⟨w,e,ex,ey,l⟩ :=
    ((h.eventually_epi_eval B).and (hx.pull.and (hy.pull.and hle))).exists
  rwₒ [(h.flow B).stable_le_iff hx.toStable hy.toStable w, ← e.comap_le_comap_iff, ex, ey]
  exact l

lemma eq_of (hy : F.Thread Ps B y Y) (eq : ∀ᶠ w in atTop, X w = Y w) : x = y :=
  le_antisymm (hx.le h hy (eq.mono fun _ => Eq.le)) (hy.le h hx (eq.mono fun _ => Eq.ge))

lemma codim_eventually (v : ℝ) :
    ∀ᶠ w in atTop, (W.η.ob (F.T w)).codim (X w) = (W.η.ob (F.S B v)).codim (x v) := by
  filter_upwards [hx.pull, h.eventually_epi_eval B] with w ex e
  rw [← ex, (W.η.arr_on (h.valid.eval ..)).codim_comap e (hx.reg w).le,
    Ob.codim, Ob.codim, (h.flow B).len_eq hx.toStable w v]
  congr 1
  exact (h.rank_S B w).trans (h.rank_S B v).symm

lemma codim {r : ℝ} (e : ∀ᶠ w in atTop, (W.η.ob (F.T w)).codim (X w) = r) (v : ℝ) :
    (W.η.ob (F.S B v)).codim (x v) = r := by
  obtain ⟨_,a,b⟩ := ((hx.codim_eventually h v).and e).exists
  exact a.symm.trans b

lemma res {A} (hab : B ≤ A) :
    F.Thread Ps A (fun w => (W.η.arr (F.res A B w)).comap (x w)) X where
  toStable := (h.res_hom ..).stable_comap (h.flow A) (h.flow B) hx.toStable
  pull := by
    filter_upwards [hx.pull] with w e
    rwₒ [← comap_comp, ← W.η.arr_compT, h.res_eval hab, e]

omit hx in
lemma res_ker {A} (hab : A ≤ B) :
    F.Thread Ps B (fun w => (W.η.arr (F.res B A w)).ker) (F.evalKer A) := by
  simpa only [Arr.comap_bot] using (h.thread_bot A).res h hab

lemma res_le {A} (hab : A ≤ B) (hy : F.Thread Ps A y Y)
    (hle : ∀ᶠ w in atTop, X w ≤ Y w) (w : ℝ) :
    (W.η.arr (F.res B A w)).map (x w) ≤ y w :=
  (map_le_iff_le_comap (by wt)).mpr ((hx.le h (hy.res h hab) hle) w)

lemma res_eq {A} (hab : A ≤ B) (hy : F.Thread Ps A y Y)
    (eq : ∀ᶠ w in atTop, X w ⊔ F.evalKer A w = Y w) (w : ℝ) :
    (W.η.arr (F.res B A w)).map (x w) = y w := by
  rwₒ [← (h.epi_eta_res hab w).comap_inj, Arr.comap_map, inf_of_le_left, sup_comm]
  exact congrFun ((hx.sup h (res_ker h hab)).eq_of h (hy.res h hab) eq) w

lemma upper : ∀ᶠ w in atTop, X w ≤ (W.η.ob (F.T w)).full := by
  filter_upwards [hx.pull] with w e
  rw [← e]
  wt

lemma along {G : W.C.RF} (k : G.IsRF Ps) (hy : G.Thread Ps B y Y)
    {m : SlotV → W.C.Arr} (hm : F.IsHom G m)
    (hle : ∀ᶠ w in atTop, (W.η.arr (m (.tape w))).map (X w) ≤ Y w) (w : ℝ) :
    (W.η.arr (m (.slot B w))).map (x w) ≤ y w := by
  have t : F.Thread Ps B (fun u => (W.η.arr (m (.slot B u))).comap (y u))
      (fun u => (W.η.arr (m (.tape u))).comap (Y u)) := by
    refine ⟨(hm.slot B).stable_comap (h.flow B) (k.flow B) hy.toStable, ?_⟩
    filter_upwards [hy.pull] with u e
    rwₒ [← comap_comp, ← W.η.arr_compT, hm.eval, W.η.arr_compT, comap_comp, e]
  rwₒ [Arr.map_le_iff_le_comap]
  refine hx.le h t ?_ w
  filter_upwards [hx.upper h, hle] with u hi hu
  exact (map_le_iff_le_comap (by wt)).mp hu

end Thread

section
variable (h : F.IsRF Ps)
include h

lemma IsRF.evalKer_anti {A} (hab : A ≤ B) (w : ℝ) :
    F.evalKer B w ≤ F.evalKer A w := by
  rwₒ [evalKer, evalKer, ← h.res_eval hab, W.η.arr_compT, ker_comp]
  apply ker_le_comap

lemma IsRF.rad_evalKer (B : Box) (p : Nat.Primes) (u v : ℝ) :
    (W.η.arr (F.tape.rad p u v)).map (F.evalKer B u) ≤ F.evalKer B v := by
  rwₒ [evalKer, evalKer, Arr.map_le_iff_le_comap, ← ker_comp, ← W.η.arr_compT,
    (h.eval_hom B).rad, W.η.arr_compT, ker_comp]
  apply ker_le_comap

lemma IsRF.along_evalKer {G : W.C.RF} (k : G.IsRF Ps)
    {m : SlotV → W.C.Arr} (hm : F.IsHom G m) (B : Box) (w : ℝ) :
    (W.η.arr (m (.tape w))).map (F.evalKer B w) ≤ G.evalKer B w := by
  rwₒ [evalKer, evalKer, Arr.map_le_iff_le_comap, ← ker_comp, ← W.η.arr_compT,
    ← hm.eval, W.η.arr_compT, ker_comp]
  apply ker_le_comap

end

end Table
end OAI.NumberTheory.BSD.RADCOM.Sheet
