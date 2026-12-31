module

public import OAI.CategoryTheory.Langlands.RibbonGr.GrDeg
public import OAI.NumberTheory.Langlands.AFBasic

/-! # Subobjects split across different grades -/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] {X Y : Gr C} {i : ℝ}

theorem prod_pull (hx : Single X i) (hy : proj Y i = 0) (S : Sb (bip X Y)) :
    (bip.inl.pull S).prod (bip.inr.pull S) = S := by
  have hp : proj (bip X Y) i = bip.fst ≫ₐ bip.inl := by
    apply bip.ext_in <;> rw [proj_nat]
    · simp [hx.proj]
    · simp [hy]
  apply Sb.ext
  intro x
  let a : El (bip X Y) := bip.inl.act (bip.fst.act x)
  let b : El (bip X Y) := bip.inr.act (bip.snd.act x)
  have e : a + b = x := bip.pair_eta x
  change a ∈ S ∧ b ∈ S ↔ x ∈ S
  constructor
  · rintro ⟨ha,hb⟩
    rw [← e]
    exact S.add_mem ha hb
  · intro hx'
    have : proj (bip X Y) i x ∈ S := by
      obtain ⟨y,rfl⟩ := Sb.mem_iff.mp hx'
      rw [← Mor.seq_apply, ← proj_nat, Mor.seq_apply]
      exact S.incl_mem _
    rw [hp, Mor.seq_apply] at this
    refine ⟨this, ?_⟩
    rw [show b = x - a from eq_sub_of_add_eq' e]
    exact S.sub_mem hx' this

section
variable {A B : C}

theorem mem_left (S : Sb A) (T : Sb B) (x) :
    (bip.inl : Mor A (bip A B)) x ∈ S.prod T ↔ x ∈ S := by
  rw [Sb.mem_prod, ← Mor.seq_apply, ← Mor.seq_apply, bip.inl_fst, bip.inl_snd]
  simp

theorem mem_right (S : Sb A) (T : Sb B) (y) :
    (bip.inr : Mor B (bip A B)) y ∈ S.prod T ↔ y ∈ T := by
  rw [Sb.mem_prod, ← Mor.seq_apply, ← Mor.seq_apply, bip.inr_fst, bip.inr_snd]
  simp

theorem Signed.push {f : Mor A B} (s : Signed C) (hf : f.Monic) (S : Sb A) :
    s.d (f.push S).obj = s.d S.obj :=
  s.iso ((f.push S).incl_monic.iso (S.incl_monic.seq hf) (by simp [Mor.range_seq]))

theorem Signed.prod (s : Signed C) (S : Sb A) (T : Sb B) :
    s.d (S.prod T).obj = s.d S.obj + s.d T.obj := by
  rw [← s.plus]
  exact s.iso ((S.prod T).incl_monic.iso (bip.monic_map S.incl_monic T.incl_monic)
    (by simp [bip.range_map]))

end

def prodIso (hx : Single X i) (hy : proj Y i = 0) :
    Sb X × Sb Y ≃o Sb (bip X Y) where
  toFun s := s.1.prod s.2
  invFun S := (bip.inl.pull S, bip.inr.pull S)
  left_inv s := Prod.ext (Sb.ext (mem_left s.1 s.2)) (Sb.ext (mem_right s.1 s.2))
  right_inv := prod_pull hx hy
  map_rel_iff' :=
    ⟨fun h =>
       ⟨fun _ hx => (mem_left ..).mp (h ((mem_left ..).mpr hx)),
        fun _ hy => (mem_right ..).mp (h ((mem_right ..).mpr hy))⟩,
     fun h _ hs => ⟨h.1 hs.1, h.2 hs.2⟩⟩
