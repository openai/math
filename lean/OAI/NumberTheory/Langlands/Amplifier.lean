module

public import OAI.NumberTheory.Langlands.StoragePack
public import OAI.NumberTheory.Langlands.StorageCountable
public import OAI.NumberTheory.Langlands.WireSys.Spectate

/-!
# Amplifier of a wire system

Think: closing explicit spectator positions, hence moving from a passive
system to one with storage positions. Using left spectator convention
(`WireSys.spectate`).

* `A : P.Amplifier K Q` gives embeddings
  `A.hide i : (P.spectate (K.bat i) _).Emb Q`
  over a battery pack `K`; compatible with increasing support.
* `A.Full` says this exhausts `Q`.
* `A.base : P.Emb Q` is the common restriction, from the empty chart.

This file: basic definitions and lemmas. `PackOn.install` and `relocate`
are the explicit formulas for increasing support resp. renaming at chart
level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} {B : ChartBook S}
variable {i j k : B.Chart} {X : N}

namespace ChartBook
open Filter

variable (B)

/-- Large charts. -/
def tails : Filter B.Chart := comap B.loc S.tails

instance : B.tails.NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot]
  rintro ⟨s, ⟨r, hr, h⟩, hs⟩
  obtain ⟨i, rfl⟩ := B.exists_loc hr
  exact hs (show i ∈ B.loc ⁻¹' s from h _ hr le_rfl)

instance [DirectedStore S] : CountableInterFilter B.tails :=
  show CountableInterFilter (comap B.loc S.tails) from inferInstance

theorem eventually_le (i : B.Chart) : ∀ᶠ j in B.tails, B.loc i ≤ B.loc j :=
  ((B.tiny i).eventually_le).filter_mono (show map B.loc B.tails ≤ _ from map_comap_le)

end ChartBook

namespace PackOn

variable (K : PackOn B N)

/-- Pack a battery pair in front of a wire. -/
def prepend (h : B.Split i j k) (X : N) :
    IsoA (K.bat i ⊗ₒ K.bat j ⊗ₒ X) (K.bat k ⊗ₒ X) :=
  (tAssoc ..).symm.trans ((tRight X).iso (K.join h))

/-- Lift a cut to a bigger chart using an extra prefix. -/
def install (P : WireSys N) (h : B.Split i j k) (p : P.pred (K.bat j ⊗ₒ X)) :
    P.pred (K.bat k ⊗ₒ X) :=
  P.map (K.prepend h X).hom (P.ten.lcyl (K.bat i) p)

/-- Move presentation along a chart renaming. -/
def relocate (P : WireSys N) {m} (h : B.Sends m i j)
    (p : P.pred (K.bat i ⊗ₒ X)) : P.pred (K.bat j ⊗ₒ X) :=
  P.map ((K.ren h).hom ▷ₐ X) p

end PackOn

namespace WireSys

/-- A coherent family of embeddings of charts into Q. -/
structure Amplifier (P : WireSys N) (K : PackOn B N) (Q : WireSys N) where
  small : K.Small P.mass
  base : P.Emb Q
  hide (i : B.Chart) : (P.spectate (K.bat i) (small i)).Emb Q
  hide_install {i j k : B.Chart} (h : B.Split i j k) {X : N} (p : P.pred (K.bat j ⊗ₒ X)) :
    hide k (K.install P h p) = hide j p
  hide_lcyl (i : B.Chart) {X : N} (p : P.pred X) :
    hide i (P.ten.lcyl (K.bat i) p) = base p

namespace Amplifier

variable {P Q R : WireSys N} {K : PackOn B N} (A : P.Amplifier K Q)

attribute [simp] hide_install hide_lcyl

/-- More convenient typing than `hide`? We use explicit spelling `close` when needed. -/
def close (i : B.Chart) (p : P.pred (K.bat i ⊗ₒ X)) : Q.pred X :=
  A.hide i p

/-- The union of charts exhausts Q. -/
def Full : Prop :=
  ∀ ⦃X⦄ (q : Q.pred X), ∃ i p, A.close i p = q

@[simp]
theorem close_install (h : B.Split i j k) (p : P.pred (K.bat j ⊗ₒ X)) :
    A.close k (K.install P h p) = A.close j p :=
  A.hide_install h p

@[simp]
theorem close_lcyl (i : B.Chart) (p : P.pred X) :
    A.close i (P.ten.lcyl (K.bat i) p) = A.base p :=
  A.hide_lcyl i p

theorem close_injective (i : B.Chart) :
    Function.Injective (A.close (X := X) i) :=
  (A.hide i).injective

variable (i)

@[simp] theorem rk_close (p : P.pred (K.bat i ⊗ₒ X)) : rk (A.close i p) = rk p :=
  (A.hide i).rk_app p

@[simp] theorem close_top : A.close i ⊤ = (⊤ : Q.pred X) := (A.hide i).app_top
@[simp] theorem close_bot : A.close i ⊥ = (⊥ : Q.pred X) := (A.hide i).app_bot

@[simp] theorem close_inf (p q : P.pred (K.bat i ⊗ₒ X)) :
    A.close i (p ⊓ q) = A.close i p ⊓ A.close i q :=
  (A.hide i).app_inf p q

@[simp] theorem close_sup (p q : P.pred (K.bat i ⊗ₒ X)) :
    A.close i (p ⊔ q) = A.close i p ⊔ A.close i q :=
  (A.hide i).app_sup p q

@[simp] theorem close_map {Y} (f : Mor X Y) (p : P.pred (K.bat i ⊗ₒ X)) :
    A.close i (P.map (K.bat i ◁ₐ f) p) = Q.map f (A.close i p) :=
  (A.hide i).app_map f p

@[simp] theorem close_pre {Y} (f : Mor X Y) (p : P.pred (K.bat i ⊗ₒ Y)) :
    A.close i (P.pre (K.bat i ◁ₐ f) p) = Q.pre f (A.close i p) :=
  (A.hide i).app_pre f p

@[simp]
theorem close_cyl12 (Y) (p : P.pred (K.bat i ⊗ₒ X)) :
    A.close i (P.ten.cyl12 Y p) = Q.ten.cyl Y (A.close i p) :=
  (A.hide i).app_cyl Y p

open Filter

variable {A}

/-- Full amplification: each cut can be lifted to all large charts. -/
theorem Full.eventually_close (h : A.Full) (q : Q.pred X) :
    ∀ᶠ i in B.tails, ∃ p, A.close i p = q := by
  obtain ⟨i, p, rfl⟩ := h q
  refine (B.eventually_le i).mono fun j hj => ?_
  obtain ⟨k, hk⟩ := B.exists_prefix hj
  exact ⟨_, A.close_install hk p⟩

section Desc

variable {α : Sort*} (h : A.Full)
variable (g : ∀ i, P.pred (K.bat i ⊗ₒ X) → α)

include h in
/-- A chartwise function descends to all cuts if compatible with installs. -/
theorem exists_desc
    (hg : ∀ ⦃i j k⦄ (s : B.Split i j k) (p), g k (K.install P s p) = g j p) :
    ∃ f : Q.pred X → α, ∀ i p, f (A.close i p) = g i p := by
  choose c r e using fun q : Q.pred X => h q
  refine ⟨fun q => g (c q) (r q), fun i p => ?_⟩
  let q := A.close i p
  change g (c q) (r q) = _
  obtain ⟨j, hj, hj'⟩ := ((B.eventually_le i).and (B.eventually_le (c q))).exists
  obtain ⟨k, hk⟩ := B.exists_prefix hj
  obtain ⟨l, hl⟩ := B.exists_prefix hj'
  rw [← hg hl, ← hg hk]
  congr 1
  exact (A.close_injective j) (by rw [close_install, close_install, e])

end Desc

variable (A)

/-- Post-compose the amplification. -/
def post (f : Q.Emb R) : P.Amplifier K R where
  small := A.small
  base := f.comp A.base
  hide i := f.comp (A.hide i)
  hide_install s _ p := congrArg f.app (A.hide_install s p)
  hide_lcyl i _ p := congrArg f.app (A.hide_lcyl i p)

@[simp]
theorem post_close (f : Q.Emb R) (i : B.Chart) (p : P.pred (K.bat i ⊗ₒ X)) :
    (A.post f).close i p = f (A.close i p) := rfl

variable {A}

@[ext]
theorem ext {A' : P.Amplifier K Q}
    (h : ∀ i {X} (p : P.pred (K.bat i ⊗ₒ X)), A.close i p = A'.close i p) : A = A' := by
  have he : A.base = A'.base := Emb.ext fun p => by
    rw [← close_lcyl _ B.empty, ← close_lcyl A' B.empty, h]
  have e : A.hide = A'.hide := funext fun i => Emb.ext fun p => h i p
  cases A
  cases A'
  cases he; cases e
  rfl

theorem Full.emb_ext (h : A.Full) {f g : Q.Emb R}
    (e : ∀ i {X} (p : P.pred (K.bat i ⊗ₒ X)), f (A.close i p) = g (A.close i p)) : f = g := by
  refine Emb.ext fun q => ?_
  obtain ⟨i, p, rfl⟩ := h q
  exact e i p

theorem exists_lift (h : A.Full) (L : P.Amplifier K R) :
    ∃ f : Q.Emb R, A.post f = L := by
  choose f e using fun X => exists_desc (X := X) h (fun i => L.close i) (fun _ _ _ s => L.close_install s)
  have ea {X} i (p : P.pred (K.bat i ⊗ₒ X)) : f X (A.close i p) = L.close i p := e X i p
  refine ⟨{
    app := fun {X} => f X
    app_top := by intro X; rw [← A.close_top B.empty, ea, close_top]
    app_bot := by intro X; rw [← A.close_bot B.empty, ea, close_bot]
    app_inf := by
      intro X p q
      obtain ⟨i, ⟨p', rfl⟩, q', rfl⟩ := ((h.eventually_close p).and (h.eventually_close q)).exists
      rw [← close_inf, ea, ea, ea, close_inf]
    app_sup := by
      intro X p q
      obtain ⟨i, ⟨p', rfl⟩, q', rfl⟩ := ((h.eventually_close p).and (h.eventually_close q)).exists
      rw [← close_sup, ea, ea, ea, close_sup]
    app_map := by
      intro X Y g p
      obtain ⟨i, p, rfl⟩ := h p
      rw [← close_map, ea, ea, close_map]
    app_pre := by
      intro X Y g p
      obtain ⟨i, p, rfl⟩ := h p
      rw [← close_pre, ea, ea, close_pre]
    app_cyl := by
      intro Y X p
      obtain ⟨i, p, rfl⟩ := h p
      rw [← close_cyl12, ea, ea, close_cyl12]
    rk_app := by
      intro X p
      obtain ⟨i, p, rfl⟩ := h p
      rw [ea, rk_close, rk_close]
  }, ?_⟩
  exact ext fun i _ p => ea i p

/-- Lift an amplifier to a wire-system embedding out of a full one. -/
def Full.lift (h : A.Full) (L : P.Amplifier K R) : Q.Emb R :=
  (exists_lift h L).choose

theorem Full.post_lift (h : A.Full) (L : P.Amplifier K R) :
    A.post (h.lift L) = L :=
  (exists_lift h L).choose_spec

@[simp]
theorem Full.lift_close (h : A.Full) (L : P.Amplifier K R) (i : B.Chart)
    (p : P.pred (K.bat i ⊗ₒ X)) :
    (h.lift L) (A.close i p) = L.close i p := by
  rw [← post_close, h.post_lift]

@[simp]
theorem Full.lift_base (h : A.Full) (L : P.Amplifier K R) (p : P.pred X) :
    h.lift L (A.base p) = L.base p := by
  rw [← A.close_lcyl B.empty, lift_close, close_lcyl]

end Amplifier
end WireSys
end OAI.NumberTheory.Langlands
