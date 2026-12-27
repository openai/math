module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Tape
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Constructing operations on the tape

Unary operations by mapping each pad; binary by mapping each pair of composable
pads. The operations just need to respect raising the pads.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

namespace Band

/-- Build an additive map by giving its graph on pure elements. -/
lemma by_graph (B : Band) {N : Type*} [AddCommGroup N] (P : Grid → B → N → Prop)
    (total : ∀ t x, B.Pure t x → ∃ y, P t x y)
    (unique : ∀ {t x y z}, P t x y → P t x z → y = z)
    (add : ∀ {t x a y b}, P t x a → P t y b → P t (x+y) (a+b))
    (pure : ∀ {t x y}, P t x y → B.Pure t x) :
    ∃ f : B →+ N, ∀ {t x y}, P t x y → f x = y := by
  choose v spec using fun t x => total t (B.part t x) (B.pure_part ..)
  have zero t : P t 0 0 := by
    obtain ⟨z,h⟩ := total t 0 (B.pure_zero _)
    have : z + z = z := unique (by simpa using add h h) h
    simpa [show z = 0 by simpa using this] using h
  have fin x : Function.HasFiniteSupport (v · x) :=
    (B.fin x).subset (fun t ht (h : B.part t x = 0) => ht (unique (spec t x) (h.symm ▸ zero t)))
  have add' x y : ∑ᶠ t, v t (x+y) = (∑ᶠ t, v t x) + ∑ᶠ t, v t y := by
    rw [← finsum_add_distrib (fin x) (fin y)]
    exact finsum_congr fun t => unique (spec ..) ((B.part t).map_add x y ▸
      add (spec ..) (spec ..))
  refine ⟨AddMonoidHom.mk' (fun x => ∑ᶠ t, v t x) add', ?_⟩
  intro t x y h
  rw [AddMonoidHom.mk'_apply, finsum_eq_single _ t]
  · exact unique (spec ..) ((pure h).symm ▸ h)
  · intro j hj
    exact unique (spec ..) (by rw [(pure h).part,_root_.ite_eq_right hj]; exact zero _)

lemma by_graph₂ (B C : Band) {N : Type*} [AddCommGroup N]
    (P : Grid → Grid → B → C → N → Prop)
    (total : ∀ t s x y, B.Pure t x → C.Pure s y → ∃ z, P t s x y z)
    (unique : ∀ {t s x y z w}, P t s x y z → P t s x y w → z = w)
    (add₁ : ∀ {t s x x' y z z'}, P t s x y z → P t s x' y z' → P t s (x+x') y (z+z'))
    (add₂ : ∀ {t s x y y' z z'}, P t s x y z → P t s x y' z' → P t s x (y+y') (z+z'))
    (pure : ∀ {t s x y z}, P t s x y z → B.Pure t x ∧ C.Pure s y) :
    ∃ f : B →+ C →+ N, ∀ {t s x y z}, P t s x y z → f x y = z := by
  let Q (t) (x) (g : C →+ N) : Prop :=
    B.Pure t x ∧ ∀ s y, C.Pure s y → P t s x y (g y)
  have qt t x (hx : B.Pure t x) : ∃ g, Q t x g := by
    obtain ⟨g,hg⟩ := C.by_graph (fun s y z => P t s x y z)
      (fun s y => total t s x y hx) (fun p => unique p) (fun p => add₂ p)
      (fun p => (pure p).2)
    refine ⟨g,hx,fun s y hy => ?_⟩
    obtain ⟨z,p⟩ := total t s x y hx hy
    rwa [hg p]

  obtain ⟨f,hf⟩ := B.by_graph Q qt
    (by
      intro t x g g' p p'
      ext y
      induction y using Band.induction with
      | pure s y hy => exact unique (p.2 s y hy) (p'.2 s y hy)
      | add _ _ h k => rw [map_add,map_add,h,k])
    (fun p p' => ⟨p.1.add p'.1,fun s y hy => add₁ (p.2 s y hy) (p'.2 s y hy)⟩)
    (fun p => p.1)
  refine ⟨f,?_⟩
  intro t s x y z h
  obtain ⟨g,p⟩ := qt t x (pure h).1
  rw [hf p]
  exact unique (p.2 s y (pure h).2) h

end Band

lemma Pad.exists_triple (t s : Grid) (n : ℤ) :
    ∃ a b c : Pad, b.pt - a.pt = t ∧ c.pt - b.pt = s ∧ n ≤ a.pt.2 ∧ n ≤ b.pt.2 := by
  let p : Grid := (0,max (max (max 0 n) (max (-t.2) (n - t.2))) (-s.2 - t.2))
  refine ⟨⟨p, ?_⟩, ⟨t+p, ?_⟩, ⟨s+(t+p), ?_⟩, add_sub_cancel_right ..,
    add_sub_cancel_right .., ?_, ?_⟩ <;>
    simp only [p,Prod.snd_add] <;> omega

namespace Tape

universe u v

variable {V : Pad → Pad → Type u} [∀ a b, AddCommGroup (V a b)] {r : Roll V} (T : Tape r)
  {W : Pad → Pad → Type v} [∀ a b, AddCommGroup (W a b)] {q : Roll W} (S : Tape q)
  {N : Type*} [AddCommGroup N]

/-- Pure elements are representable between any sufficiently high pads with
the right difference in bidegrees. -/
lemma high {t x} (h : T.band.Pure t x) :
    ∃ n : ℤ, ∀ (a b : Pad), b.pt - a.pt = t → n ≤ a.pt.2 →
      ∃ u : V a b, T.stamp u = x := by
  obtain ⟨a,b,u,rfl,rfl⟩ := T.output h
  exact ⟨a.pt.2, fun c d h k => ⟨_, T.stamp_raise ⟨h.symm,k⟩ u⟩⟩

lemma output₂ {t s x y} (h : T.band.Pure t x) (k : S.band.Pure s y) :
    ∃ a b c, ∃ (u : V a b) (v : W b c),
      b.pt - a.pt = t ∧ c.pt - b.pt = s ∧ T.stamp u = x ∧ S.stamp v = y := by
  obtain ⟨n,f⟩ := T.high h
  obtain ⟨m,g⟩ := S.high k
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := Pad.exists_triple t s (max n m)
  obtain ⟨u,i⟩ := f a b h₁ (le_trans (le_max_left ..) h₃)
  obtain ⟨v,j⟩ := g b c h₂ (le_trans (le_max_right ..) h₄)
  exact ⟨a,b,c,u,v,h₁,h₂,i,j⟩

lemma lift (μ : ∀ {a b}, V a b →+ N)
    (h : ∀ {a b c d} (i : Rise a b c d) u, μ (r.raise i u) = μ u) :
    ∃ f : T.band →+ N, ∀ {a b} (u : V a b), f (T.stamp u) = μ u := by
  let P t x y := ∃ a b, ∃ u : V a b, b.pt - a.pt = t ∧ T.stamp u = x ∧ μ u = y
  refine (T.band.by_graph P ?_ ?_ ?_ ?_).imp (fun f hf => fun u => hf ⟨_,_,u,rfl,rfl,rfl⟩)
  · intro t x hx
    obtain ⟨a,b,u,rfl,rfl⟩ := T.output hx
    exact ⟨μ u,a,b,u,rfl,rfl,rfl⟩
  · rintro _ _ _ _ ⟨a,b,u,rfl,rfl,rfl⟩ ⟨c,d,v,H,K,rfl⟩
    obtain ⟨e,f,i,j⟩ := Rise.common H.symm
    have : r.raise j v = r.raise i u := T.inj (by rw [T.stamp_raise,T.stamp_raise,K])
    rw [← h i u,← h j v,this]
  · rintro _ _ _ _ _ ⟨a,b,u,rfl,rfl,rfl⟩ ⟨c,d,v,H,rfl,rfl⟩
    obtain ⟨e,f,i,j⟩ := Rise.common H.symm
    exact ⟨e,f,r.raise i u + r.raise j v,i.deg.symm,
      by rw [map_add,T.stamp_raise,T.stamp_raise],by rw [map_add,h,h]⟩
  · rintro _ _ _ ⟨_,_,u,rfl,rfl,-⟩
    exact T.pure u

lemma lift₂ (μ : ∀ {a b c}, V a b →+ W b c →+ N)
    (h : ∀ {a b c d e f} (i : Rise a b d e) (j : Rise b c e f) u v,
      μ (r.raise i u) (q.raise j v) = μ u v) :
    ∃ p : T.band →+ S.band →+ N, ∀ {a b c} (u : V a b) (v : W b c),
      p (T.stamp u) (S.stamp v) = μ u v := by
  let R (x y z) (a b c) := ∃ (u : V a b) (v : W b c),
    T.stamp u = x ∧ S.stamp v = y ∧ μ u v = z
  let P (t s : Grid) (x y z) := ∃ a b c : Pad, b.pt - a.pt = t ∧ c.pt - b.pt = s ∧
    R x y z a b c
  have rep {t s x y z} (hp : P t s x y z) : ∃ n : ℤ, ∀ a b c : Pad,
      b.pt - a.pt = t → c.pt - b.pt = s →
      n ≤ a.pt.2 → n ≤ b.pt.2 → R x y z a b c := by
    obtain ⟨a,b,c,rfl,rfl,u,v,rfl,rfl,rfl⟩ := hp
    refine ⟨max a.pt.2 b.pt.2, fun d e f a₁ a₂ a₃ a₄ => ?_⟩
    have i : Rise a b d e := ⟨a₁.symm,le_trans (le_max_left ..) a₃⟩
    have j : Rise b c e f := ⟨a₂.symm,le_trans (le_max_right ..) a₄⟩
    exact ⟨_,_,T.stamp_raise i u,S.stamp_raise j v,h i j u v⟩

  have join {t s x y z x' y' z'} (hp : P t s x y z) (hp' : P t s x' y' z') :
      ∃ a b c : Pad, b.pt - a.pt = t ∧ c.pt - b.pt = s ∧ R x y z a b c ∧
        R x' y' z' a b c := by
    obtain ⟨n,k⟩ := rep hp
    obtain ⟨m,k'⟩ := rep hp'
    obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := Pad.exists_triple t s (max n m)
    exact ⟨a,b,c,h₁,h₂,k a b c h₁ h₂ (by omega) (by omega),
      k' a b c h₁ h₂ (by omega) (by omega)⟩
  refine (T.band.by_graph₂ S.band P ?_ ?_ ?_ ?_ ?_).imp
    (fun p hp => fun u v => hp ⟨_,_,_,rfl,rfl,u,v,rfl,rfl,rfl⟩)
  · intro t s x y h k
    obtain ⟨a,b,c,u,v,rfl,rfl,rfl,rfl⟩ := T.output₂ S h k
    exact ⟨μ u v,a,b,c,rfl,rfl,u,v,rfl,rfl,rfl⟩
  · intro t s x y z z' p p'
    obtain ⟨a,b,c,-,-,⟨u,v,rfl,rfl,rfl⟩,u',v',h,k,rfl⟩ := join p p'
    rw [T.inj h,S.inj k]
  · intro t s x x' y z z' p p'
    obtain ⟨a,b,c,i,j,⟨u,v,rfl,rfl,rfl⟩,u',v',rfl,k,rfl⟩ := join p p'
    exact ⟨a,b,c,i,j,u+u',v,map_add ..,rfl,by rw [S.inj k,map_add]; rfl⟩
  · intro t s x y y' z z' p p'
    obtain ⟨a,b,c,i,j,⟨u,v,rfl,rfl,rfl⟩,u',v',k,rfl,rfl⟩ := join p p'
    exact ⟨a,b,c,i,j,u,v+v',rfl,map_add ..,by rw [T.inj k,map_add]⟩
  · rintro _ _ _ _ _ ⟨_,_,_,rfl,rfl,u,v,rfl,rfl,-⟩
    exact ⟨T.pure u,S.pure v⟩

end Tape

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
