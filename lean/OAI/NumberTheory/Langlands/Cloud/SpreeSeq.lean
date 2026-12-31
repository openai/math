module

public import OAI.NumberTheory.Langlands.SpreeWhisk
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-!
# Sequencing specializations; embeddings as specializations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires

variable {A B D : Cloud} {X Y : A.N} {d : ℝ}
variable {F : AF A.N B.N} {G : AF B.N D.N}
variable {f : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))}

namespace Spree

variable (s : A.Spree B F) (t : B.Spree D G)

def seq : A.Spree D (F.seq G) where
  scale := t.scale * s.scale
  pos := mul_pos t.pos s.pos
  sp p := t.sp (s.sp p)
  sp_bot _ _ := by rw [sp_bot, sp_bot]
  sp_top _ _ := by rw [sp_top, sp_top]
  inc u _ _ h := t.inc _ (s.inc _ h)
  len_sp _ := by rw [len_sp, len_sp, mul_assoc]
  sp_pull_down _ _ := by rw [sp_pull_down, sp_pull_down]; rfl

@[simp]
lemma seq_scale : (s.seq t).scale = t.scale * s.scale := rfl

lemma seq_sp (p : Sb (A.W.eval d X)) : (s.seq t).sp p = t.sp (s.sp p) := rfl

variable {s t}

lemma Rel.then_iff (h : s.Rel d f g)
    {k : Mor (D.W.eval d (G (F X))) (D.W.eval d (G (F Y)))} :
    (s.seq t).Rel d f k ↔ t.Rel d g k := by
  rw [Rel, seq_sp, h, rel_seq_iff F]; rfl

lemma Rel.then_spree {k} (h : s.Rel d f g) (h' : t.Rel d g k) :
    (s.seq t).Rel d f k := h.then_iff.mpr h'

lemma Rel.then_print_iff (h : s.Rel d f g) :
    (s.seq t).Print d f ↔ t.Print d g :=
  exists_congr fun _ => h.then_iff

lemma Rel.then_covers_iff (h : s.Rel d f g) (hc : s.Covers d f) :
    (s.seq t).Covers d f ↔ t.Covers d g := by
  refine exists_congr fun k => and_congr h.then_iff ?_
  rw [seq_sp, ← h.covers_iff_range.mp hc]

lemma Scalar.seq [A.Central] [B.Central] [D.Central] (hs : s.Scalar) (ht : t.Scalar) :
    (s.seq t).Scalar :=
  fun _ _ _ => (hs ..).then_spree (ht ..)

lemma Move.seq [ExtensionKit.{0,0}] {a b c} (hs : s.Move a b) (ht : t.Move b c) :
    (s.seq t).Move a c := by
  intro _ _ p; rw [seq_sp, hs, ht, seq_sp]

end Spree

namespace Emb

variable [ExtensionKit.{0,0}] (e : A.Emb B)

def spree : A.Spree B e.F.toAF where
  scale := 1
  pos := zero_lt_one
  sp := e.sub
  sp_bot := e.sub_bot
  sp_top := e.sub_top
  inc u p q h := by
    have h := e.sub_mono h
    rw [sub_push, arr_eval] at h
    exact h
  len_sp _ := by rw [sb_sub, one_mul]
  sp_pull_down h p := by rw [sub_pull, arr_down]

@[simp]
lemma spree_scale : e.spree.scale = 1 := rfl

lemma spree_sp (p : Sb (A.W.eval d X)) : e.spree.sp p = e.sub p := rfl

lemma rel_arr (f : Mor (A.W.eval d X) (A.W.eval d Y)) :
    e.spree.Rel d f (e.arr f) :=
  e.extended.sub_graph_seq (.id _) f

lemma covers (f : Mor (A.W.eval d X) (A.W.eval d Y)) : e.spree.Covers d f :=
  ⟨_, e.rel_arr _, (e.sub_range f).symm⟩

lemma spree_whisk (Z : A.N) :
    e.spree.Whisk Z (e.F Z) (fun X => e.F.mul X Z) :=
  fun _ _ p => e.sub_cyl _ p

variable {e}

lemma Move.spree_move {m n} (h : e.Move m n) : e.spree.Move m n :=
  fun _ _ p => h.sub p

lemma Central.spree_scalar [A.Central] [B.Central] (h : e.Central) : e.spree.Scalar := by
  intro d s X
  rw [← h.arr_tau]
  exact e.rel_arr _

end Emb
end OAI.NumberTheory.Langlands.Cloud
