module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Read

/-!
# Reading cochains of a lens

As for Germ block cochains, reading at any subface.
The encoding into the fixed stage.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

abbrev Block {R : Type} [Ring R] {h : ℝ} (G : Germ R h) (J : Finset ℕ) : DC R :=
  G.extend.block J

theorem live_iff {J s : Finset ℕ} : Live J s ↔ Face J s :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ne,h.sub⟩⟩

theorem Face.live {J s : Finset ℕ} (k : Face J s) : Live J s :=
  live_iff.mpr k

namespace Lens

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

/-- Extended reading on a possibly larger probing face. -/
def trip (u : Tape C) (D : ShortFan h) (s : Finset ℕ) :
    L.stage.whole →ₗ[R] G.val D :=
  if a : InPlay J D ∧ Face J s ∧ s ⊆ D.val.face then
    (L.read _ u D).comp ((L.stage.arr a.2.2 a.2.1 a.1.face).comp
      (L.stage.get a.2.1.range))
  else 0

theorem trip_good (k : InPlay J D) (l : Face J s) (a : s ⊆ D.val.face) (u x) :
    L.trip u D s x = L.read _ u D (L.stage.arr a l k.face (L.stage.get l.range x)) := by
  rw [trip,dite_eq_left (And.intro k (And.intro l a))]
  rfl

theorem trip_bad (l : ¬Face J s) (u D) : L.trip u D s = 0 :=
  dite_eq_right (fun b => l b.2.1)

theorem trip_full (k : InPlay J D) (u x) :
    L.trip u D D.val.face x =
      L.read _ u D (L.stage.get k.face.range x) := by
  rw [L.trip_good k k.face le_rfl,L.stage.self]

theorem trip_at (k : Face J s) (p : L.probe s u D) (x) :
    L.trip u D s x = L.read s u D (L.stage.get k.range x) := by
  obtain rfl := L.face p
  exact L.trip_full k.sub u x

def Probe (u : Tape C) (D : ShortFan h) := L.probe D.val.face u D

theorem trip_ext {x y}
    (g : ∀ u D, InPlay J D → L.Probe u D →
      L.trip u D D.val.face x = L.trip u D D.val.face y) : x = y := by
  refine L.stage.ext (fun s k => L.read_ext (fun u D p => ?_))
  obtain rfl := L.face p
  rw [← L.trip_full k.sub, ← L.trip_full k.sub]
  exact g u D k.sub p

theorem trip_fixed (u D s x) :
    L.e u D (L.trip u D s x) = L.trip u D s x := by
  unfold trip; split; exact L.read_fixed ..
  simp

theorem trip_match (m : Match D.val.face u v) (s x) :
    L.trip u D s x = L.trip v D s x := by
  unfold trip; split; exact L.read_match m _ _
  rfl

theorem trip_res (k : InPlay J D) (p : L.Probe u D) (q : L.Probe u E)
    (a : D ≤ E) (b : s ⊆ E.val.face) (x) :
    L.e u D (G.res a (L.trip u E s x)) = L.trip u D s x := by
  by_cases l : Face J s
  · rw [L.trip_good (k.up a) l b,L.trip_good k l (b.trans a.1),
      ← L.read_arr a.1 (k.up a).face k.face _ p q a,L.stage.paste]
  · simp [L.trip_bad l]

theorem trip_p (u D s d x) :
    L.trip u D s (L.stage.whole.p d x) = if d = #s then L.trip u D s x else 0 := by
  unfold trip; split
  · simp only [LinearMap.comp_apply]
    rw [L.stage.at_p]; split; rfl; rw [map_zero,map_zero]
  · simp

theorem trip_d (k : InPlay J D) (l : Face J s) (a : s ⊆ D.val.face) (u x) :
    L.trip u D s (L.stage.whole.d x) =
      ∑ i ∈ s, Cell.sign s i • L.trip u D (s.erase i) x := by
  rw [L.trip_good k l a,L.stage.at_d,map_sum,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  split
  next b =>
    rw [map_zsmul,map_zsmul,L.stage.paste,L.trip_good k b.toFace ((erase_subset ..).trans a)]
  next b =>
    rw [L.trip_bad (fun m => b m.range),map_zero,map_zero,LinearMap.zero_apply,smul_zero]

abbrev incl := L.diff.embed.whole

theorem incl_inj : Injective L.incl.f :=
  L.diff.embed.cx_inj (fun _ _ => Subtype.val_injective)

theorem trip_diff (u D s x) :
    L.trip u D s (L.diff.whole.f x) =
      L.trip (wind 1 u) D s x - L.trip u D s x := by
  unfold trip; split
  · simp only [LinearMap.comp_apply]
    rw [L.diff.cx_get,L.diff.comm,L.read_diff]
  · simp

theorem trip_invariant (u D s x n) :
    L.trip (wind n u) D s (L.incl.f x) = L.trip u D s (L.incl.f x) := by
  unfold trip; split
  next a =>
    simp only [LinearMap.comp_apply]
    rw [L.diff.embed.cx_get,← L.read_deck,← L.deck_arr]
    let v := L.fixedStage.get a.2.1.range x
    rw [L.invariant _ a.2.1 (L.diff.embed.app _ _ v) v.prop]
  · rfl

/-! Encoding -/

theorem make (k : Face J s) (x : Block G J) :
    ∃ y : L.fixedStage.obj s k, ∀ u D, L.probe s u D →
      L.read s u D y.val = L.e u D (G.read J D s x) := by
  let z (u D) := if L.probe s u D then L.e u D (G.read J D s x) else 0
  have hz (u) : L.Entry s u (z u) := by
    refine ⟨fun n => ite_eq_right n, fun p q a => ?_⟩
    unfold z e
    rw [ite_eq_left p,ite_eq_left q,L.factor _ (L.play k p),G.res_read a k.live (L.face q).ge]
  let y : L.family s := ⟨fun u => ⟨z u,hz u⟩,by
    intro u v m
    funext D
    change z u D = z v D
    unfold z
    refine if_ctx_congr (by rw [L.localize m]) (fun p => ?_) (fun _ => rfl)
    rw [L.agree k p m.symm]⟩
  have hy : L.deck 1 s y = y := L.read_ext (fun u D _ => by
    rw [L.read_deck]
    change z (wind 1 u) D = z u D
    unfold z; rw [L.periodic]; rfl)
  exact ⟨⟨y,(L.diff_zero s k y).mpr hy⟩, fun u D p => show z u D = _ from ite_eq_left p⟩

def seed (x : Block G J) : L.fixedStage.whole :=
  L.fixedStage.cochain (fun _ k => (L.make k.toFace x).choose)

theorem trip_seed (k : InPlay J D) (p : L.Probe u D) (a : s ⊆ D.val.face) (x) :
    L.trip u D s (L.incl.f (L.seed x)) = L.e u D (G.read J D s x) := by
  by_cases l : Face J s
  · obtain ⟨E,q,b⟩ := L.extend l k.face a p
    rw [L.trip_good k l a,L.read_arr a l _ _ p q b,L.diff.embed.cx_get]
    change L.e u D (G.res b (L.read _ _ _ (L.make l x).choose.val)) = _
    rw [(L.make l x).choose_spec _ _ q]
    unfold e
    rw [L.factor _ k, G.res_read b l.live (L.face q).ge]
  · rw [G.read_bad D (fun c => l (live_iff.mp c.1)), L.trip_bad l]; simp

def encode₀ : Block G J →ₗ[R] L.fixedStage.whole where
  toFun := L.seed
  map_add' x y := L.incl_inj (L.trip_ext (fun _ _ k p => by
    rw [L.trip_seed k p le_rfl,map_add,map_add,map_add,map_add,
      L.trip_seed k p le_rfl,L.trip_seed k p le_rfl]))
  map_smul' c x := L.incl_inj (L.trip_ext (fun _ _ k p => by
    rw [L.trip_seed k p le_rfl,map_smul,map_smul,map_smul,map_smul,L.trip_seed k p le_rfl]
    rfl))

def encode : Block G J ⟶d L.fixedStage.whole where
  f := L.encode₀
  p_f d x := L.incl_inj (L.trip_ext (fun _ _ k p => by
    change L.trip _ _ _ (L.incl.f (L.fixedStage.whole.p _ (L.seed x))) = L.trip _ _ _ (L.incl.f (L.seed _))
    rw [← L.incl.p_f, L.trip_p, L.trip_seed k p le_rfl, L.trip_seed k p le_rfl,G.read_p]
    split; rfl; rw [map_zero]))
  d_f x := L.incl_inj (L.trip_ext (fun _ _ k p => by
    change L.trip _ _ _ (L.incl.f (L.fixedStage.whole.d (L.seed x))) = L.trip _ _ _ (L.incl.f (L.seed _))
    rw [← L.incl.d_f,L.trip_d k k.face le_rfl,L.trip_seed k p le_rfl,G.read_d _ k.face.live le_rfl,
      map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_zsmul,L.trip_seed k p (erase_subset i _) ])))

theorem trip_encode (k : InPlay J D) (p : L.Probe u D) (a : s ⊆ D.val.face) (x) :
    L.trip u D s (L.incl.f (L.encode.f x)) = L.e u D (G.read J D s x) :=
  L.trip_seed k p a x

end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
