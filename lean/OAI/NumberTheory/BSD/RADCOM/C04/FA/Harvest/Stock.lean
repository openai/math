module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Tape
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Extend
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic

/-!
# Lift to the restriction category
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve} [V.RRegular P]
variable (o : Orchard V P E)
variable {A B C : HMat ℕ} {e f : TI} {v : QRow ℕ}

/-- A presentation of an assembled tape. -/
structure Holds (A : HMat ℕ) (F : V.C.RF) : Prop where
  rat : A.EntriesIn qRat
  rf : F.IsRF P
  tape : F.tape = o.tape A
  eval : Rich A → ∀ B, ∀ᶠ w in atTop, F.evalKer B w = o.bare (A, w) B

/-- Lift the diagram at matrix widths (allowing horizontal moves). -/
structure Stock where
  obj : HMat ℕ → (V.R P).Ob
  arr : HMat ℕ → HMat ℕ → TI → (V.R P).Arr
  holds {A : HMat ℕ} : A.EntriesIn qRat → o.Holds A (V.rf (obj A))
  on {A B : HMat ℕ} {e : TI} : (∀ w, Edge P (A,w) (B,w) e) → (arr A B e :ₒ obj A ⟶ obj B)
  arr_eq {A B : HMat ℕ} {e : TI} : (∀ w, Edge P (A,w) (B,w) e) →
    ∀ w, (V.vertex P (.tape w)).arr (arr A B e) = o.arr (A,w) (B,w) e

namespace Holds

variable {o} {F : V.C.RF} (h : o.Holds A F)
omit [V.RRegular P]
include h

lemma rho : F.ρ = density A := by
  rw [Table.ρ, h.tape, o.mult h.rat]

lemma obj (w) : F.T w = o.obj (A, w) :=
  congrArg (fun t : V.C.Radial => t.obj w) h.tape

lemma rad {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    F.tape.rad p u v = o.arr (A,u) (A,v) (TI.digit p (v-u)) := by
  rw [h.tape, o.rad A hp hu]

end Holds

lemma exists_obj [SlotCompletion] [V.FormComplete] [V.TorComplete] (ha : A.EntriesIn qRat) :
    ∃ M : (V.R P).Ob, o.Holds A (V.rf M) := by
  rcases (density_nonneg A).eq_or_lt with h|h
  · refine ⟨0, ha, V.isRF 0, ?_, fun k => (k.pos.ne h).elim⟩
    have ht := (V.isRF (0 : (V.R P).Ob)).tape.mult_eq_zero_iff.mp (by
      rw [Table.tape_mult, Coh.rho_rf, Ob.rk_zero])
    exact ht.trans ((o.isTape ha).mult_eq_zero_iff.mp (by rw [o.mult ha, ← h])).symm
  · obtain ⟨F, hf, ht, -, hk⟩ := SlotCompletion.exists_rf (o.late ⟨ha, h⟩)
    obtain ⟨M, rfl⟩ := (V.rack P).exists_ob hf
    exact ⟨M, ha, hf, ht, fun _ => hk⟩

omit [V.RRegular P] in
lemma tape_hom (h : ∀ w, Edge P (A,w) (B,w) e) :
    (o.tape A).IsHom (o.tape B) (fun w => o.arr (A,w) (B,w) e) := by
  refine ⟨fun w => o.on (h w), ?_⟩
  rintro ⟨p,u,v⟩
  change o.arr (A,v) (B,v) e ⊚ (o.tape A).rad p u v =
    (o.tape B).rad p u v ⊚ o.arr (A,u) (B,u) e
  by_cases k : p ∈ P ∧ u ≤ v
  · rw [o.rad A k.1 k.2, o.rad B k.1 k.2]
    exact o.square (.radix (h u).src k.1 k.2) (h v) (h u) (.radix (h u).tgt k.1 k.2)
  · rw [o.rad_bad A k, o.rad_bad B k, Arr.comp_zero, Arr.zero_comp, (o.on (h v)).tgt,
      (o.on (h u)).src]

lemma exists_arr {M N : (V.R P).Ob}
    (ha : o.Holds A (V.rf M)) (hb : o.Holds B (V.rf N))
    (h : ∀ w, Edge P (A,w) (B,w) e) :
    ∃ f, (f :ₒ M ⟶ N) ∧ ∀ w, (V.vertex P (.tape w)).arr f = o.arr (A,w) (B,w) e := by
  have ht := o.tape_hom h
  rw [← ha.tape, ← hb.tape] at ht
  suffices hk : ∀ S, ∀ᶠ w in atTop,
      (V.η.arr (o.arr (A,w) (B,w) e)).map ((V.rf M).evalKer S w) ≤ (V.rf N).evalKer S w by
    obtain ⟨m, hm, he⟩ := ha.rf.extend hb.rf.toSharpRF ht hk
    obtain ⟨f, hf, rfl⟩ := (V.rack P).exists_arr hm
    exact ⟨f, hf, he⟩
  intro S
  rcases (density_nonneg A).eq_or_lt with hp|hp
  · refine Eventually.of_forall fun w => (Arr.map_le_im ..).trans ?_
    rw [o.gen_im (h w)]
    have hz : o.image (B,w) e = ⊥ := by
      rw [← Cut.len_eq_zero, o.len_image (h w).tgt (h w).step, ← eq_sub_of_add_eq (h w).add_wt]
      simp [massAt, ← hp]
    rw [hz]; exact bot_le
  · have hA : Rich A := ⟨ha.rat, hp⟩
    have hB : Rich B := ((h 1).live ⟨hA, zero_lt_one⟩).rich
    filter_upwards [ha.eval hA S, hb.eval hB S, hA.live, eventually_ge_atTop S.mass]
      with w ha hb hw hS
    rw [ha, hb]
    exact o.bare_map (h w) hw hS

lemma exists_stock [SlotCompletion] [V.FormComplete] [V.TorComplete] : Nonempty o.Stock := by
  have : Nonempty (V.R P).Ob := ⟨0⟩
  have : Nonempty (V.R P).Arr := ⟨Ob.id 0⟩
  choose! M hM using fun A => o.exists_obj (A := A)
  choose! f hf he using fun A B e (h : ∀ w, Edge P (A,w) (B,w) e) =>
    o.exists_arr (hM A (h 0).src) (hM B (h 0).tgt) h
  exact ⟨⟨M, f, fun {A} => hM A, hf _ _ _, he _ _ _⟩⟩

namespace Stock

variable {o} (S : o.Stock)

lemma rank (ha : A.EntriesIn qRat) : (S.obj A).rk = density A := by
  rw [← Coh.rho_rf, (S.holds ha).rho]

lemma vertex_obj (ha : A.EntriesIn qRat) (w) :
    (V.vertex P (.tape w)).ob (S.obj A) = o.obj (A,w) :=
  (S.holds ha).obj w

lemma arr_zero (ha : A.EntriesIn qRat) : S.arr A A 0 = (S.obj A).id := by
  have h (w) : Edge P (A,w) (A,w) 0 := .zero ha
  have := V.reflects_vertex_one P
  refine Map.Faithful.inj (F := V.vertex P (.tape 1)) ((S.on h).par (by wt)) (by wt) (by wt) ?_
  rwₒ [S.arr_eq h, Map.arr_id, S.vertex_obj ha]
  exact o.id ha

lemma comp (h : ∀ w, Edge P (A,w) (B,w) e) (k : ∀ w, Edge P (B,w) (C,w) f) :
    S.arr B C f ⊚ S.arr A B e = S.arr A C (e + f) := by
  have h₁ := S.on h
  have h₂ := S.on k
  have h' := fun w => (h w).add (k w)
  have := V.reflects_vertex_one P
  apply Map.Faithful.inj (F := V.vertex P (.tape 1)) ((h₂.comp h₁).par (S.on h')) (by wt) (by wt)
  rwₒ [Map.arr_comp, S.arr_eq k, S.arr_eq h, S.arr_eq h']
  exact o.comp (h _) (k _)

lemma gv_obj (ha : A.EntriesIn qRat) (w) :
    (V.gv P (.tape w)).ob (S.obj A) = o.gen (A,w) :=
  congrArg V.η.ob (S.vertex_obj ha w)

lemma gv_im (h : ∀ w, Edge P (A,w) (B,w) e) (w) :
    (V.gv P (.tape w)).cut (S.arr A B e).im = (V.η.arr (o.arr (A,w) (B,w) e)).im := by
  rwₒ [Map.cut_im, ← S.arr_eq h]
  rfl

lemma sup_image_eq {D}
    (h : ∀ w, Edge P (A,w) (B,w) e) (h' : ∀ w, Edge P (B,w) (D,w) f)
    (k' : ∀ w, Edge P (C,w) (D,w) e) (hsup : e ⊔ f = e + f)
    (hm : density D + density A = density B + density C) :
    (S.arr B D f).im ⊔ (S.arr C D e).im = (S.obj D).full := by
  have hf := S.on h'
  have he := S.on k'
  have := V.reflects_gv P (i := .tape 1) (by simp)
  rwₒ [← (V.gv P (.tape 1)).cut_inj (X := S.obj D), Map.cut_sup,
       S.gv_im h', S.gv_im k', Map.cut_full, S.gv_obj (h' 1).tgt]
  exact o.cover (h 1) (h' 1) (k' 1) hsup (by simpa [massAt] using hm)

lemma image_le_sup {D g}
    (ha : ∀ w, Edge P (A,w) (D,w) e)
    (hb : ∀ w, Edge P (B,w) (D,w) f)
    (hc : ∀ w, Edge P (C,w) (D,w) g)
    (hle : o.image (D, 1) e ≤ o.image (D, 1) f ⊔ o.image (D, 1) g) :
    (S.arr A D e).im ≤ (S.arr B D f).im ⊔ (S.arr C D g).im := by
  have he := S.on ha
  have hf := S.on hb
  have hg := S.on hc
  have := V.reflects_gv P (i := .tape 1) (by simp)

  rwₒ [← (V.gv P (.tape 1)).cut_le_cut (X := S.obj D), Map.cut_sup,
       S.gv_im ha, S.gv_im hb, S.gv_im hc, o.gen_im (ha 1), o.gen_im (hb 1), o.gen_im (hc 1)]
  exact hle

end Stock
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard
