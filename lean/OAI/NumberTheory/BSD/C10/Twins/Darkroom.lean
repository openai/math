module
public import OAI.NumberTheory.BSD.C11.A.Twin.Prefix
public import OAI.NumberTheory.BSD.C10.Twins.Device.Board
public import OAI.NumberTheory.BSD.C10.Twins.ScanMask
public import OAI.NumberTheory.BSD.C10.Reactor.Coat
public import OAI.NumberTheory.BSD.Cat.External.Basic
public import OAI.NumberTheory.BSD.Cat.LinkPre
import OAI.NumberTheory.BSD.C10.Mold.Tensor

/-!
# Darkroom of generic readings

This context packages a spool, scan, and reading backend for a given carrier.
It does not need outer template embeddings yet.
We get reactor and word readings and diagram credits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Transporting readings -/

namespace OAI.NumberTheory.BSD.C10.Board
open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {A D : Deck G} {I : Type} {s : D.Shop I}
variable {P : Transport (fun _ : I => A.A.N) s.M} [P.Exact] [P.Monoidal]
variable {B : Board A s P} [B.Good]
variable {a a' : I → A.A.N.Obj} {x x' : s.M.Obj} {y : s.B.G.Obj}
variable {K : Mask A a} {H : P.Link a x} {l : s.look.Link x y} {F : s.B.Form y}
variable {K' : Mask A a'} {H' : P.Link a' x'}
variable {v : ∀ i, a i ≅ₒ a' i} {e : x ≅ₒ x'}

namespace Reading

theorem neutral (h : B.Reading K H l F) (hk : K.Light s.u) : F.Neutral := by
  obtain ⟨_, hf, hn⟩ := Good.read (B := B) hk H l
  exact h.uniq hf hk ▸ hn

theorem via_same {l' : s.look.Link x' y}
    (h : B.Reading K H l F) (he : H.relIso H' v e) (hf : l.relIso l' e (.refl _))
    (hk : K.via v = K') : B.Reading K' H' l' F := by
  simpa only [hk, AC.Form.transport_refl] using h.via he hf

section
variable {F : s.B.Form (s.look.obj x)} {F' : s.B.Form (s.look.obj x')}
variable (h : B.Reading K H (s.look.root x) F)
include h

theorem via_root (he : H.relIso H' v e) (hk : K.via v = K') :
    B.Reading K' H' (s.look.root x') (F.transport (s.look.mapIso e)) :=
  hk ▸ h.via he (s.look.root_rel_mapIso e)

theorem tensAlong (h' : B.Reading K' H' (s.look.root x') F') :
    B.Reading (K.tens K') (H.tens H') (s.look.root _) (AC.Form.tensAlong s.look F F') := by
  -- As the root/tens calculation in Outer.SpoolBasic
  let l := (s.look.root x).tens (s.look.root x')
  have hi : l.iso = s.look.tensIso x x' := by
    change (_ : _ ≅ₒ _).trans ((Iso.refl _).tens (.refl _)) = _
    rw [Iso.refl_tens_refl, Iso.trans_refl]
  have hl := l.rel_change (s.look.root _)
  rw [AddFun.Link.change_root, hi] at hl
  have hg := (h.tens h').via (H.tens H').rel_refl hl
  rw [Mask.via_refl] at hg
  exact hg

end
end Reading

namespace Credit
variable {f : Facet} {r : s.toScreen.Rep f y}

theorem via {l' : s.look.Link x' y}
    (h : B.Credit K H l r) (he : H.relIso H' v e) (hf : l.relIso l' e (.refl _))
    (hk : K.via v = K') : B.Credit K' H' l' r :=
  hk ▸ h.via_credit he hf

theorem reading (h : B.Credit K H l r) (hk : K.Good) : B.Reading K H l (r.form 1) := by
  simpa only [Facet.Zs.vv_one, hk.tr_one] using h.rotate 1

end Credit

theorem read_blank (H : P.Link a x) :
    B.Reading (.blank A _) H (s.look.root x)
      (s.B.nb (s.lift.obj (s.old.obj x))).form := by
  have h := Good.blank (B := B) H .hor
  simpa only [Deck.Screen.Rep.rebase_form, Deck.Env.neut_form, AC.Form.transport_refl]
    using h.reading (Mask.good_blank _ _)

end OAI.NumberTheory.BSD.C10.Board

/-! ## The darkroom -/

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness Stage

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {L : Stage} [L.Tensor]
variable {s : D.Shop ι} {forget : ι → Ind}
variable {T : Transport (fun _ : Ind => A.A.N) L} [T.Exact] [T.Monoidal]
variable {P : Carrier L s.M}

variable (A s forget T P) in
/-- Data for the generic part of our realizations on a carrier. -/
structure Darkroom where
  ultraT : T.Ultra indFilter
  U : Transport (fun _ : ι => A.A.N) s.M
  [exactU : U.Exact]
  [monoidalU : U.Monoidal]
  ultraU : U.Ultra s.u
  B : Board A s U
  [board_good : B.Good]
  sq : Transport.Square forget (fun _ => .id _) P.F T U
  monoidal : sq.IsMonoidal
  spool : Spool forget T P U
  compat : spool.Compatible sq
  σ : Scan A spool.piece
  basic : σ.Basic s.u
  light {I : Idx} (c : I → Pick G ι) (E : T.External) :
    (σ.wordMask spool c E).Light s.u

namespace Darkroom

attribute [instance] exactU monoidalU board_good

variable (S : Darkroom A s forget T P)
variable {I : Idx}

theorem base_exists (I : Idx) (x : QCol I) :
    ∃ F, S.B.Reading (S.σ.powerMask S.spool (plains .ver x)) (S.spool.linkPow I)
      (s.look.root (P.pow I)) F ∧ F.Neutral :=
  Board.Good.read (S.basic.light_powerMask S.spool _) _ _

/-- Read the deterministic vertical picks on powers; extend the form
by coefficients. -/
def reactor : P.Reactor s.look :=
  P.reactor₂ s.old s.lift (fun I _ x => (S.base_exists I x).choose)

theorem read_base (I : Idx) [Nonempty I] (x : QCol I) :
    S.B.Reading (S.σ.powerMask S.spool (plains .ver x)) (S.spool.linkPow I)
      (s.look.root _) (S.reactor.base I x) :=
  (S.base_exists I x).choose_spec.1

theorem read_coeff (E : T.External) :
    S.B.Reading (.blank A (fun i => E.fin (forget i))) (S.spool.externalLink E)
      (s.look.root _) (S.reactor.coeff E.lim) :=
  Board.read_blank ..

@[implicit_reducible] def extOf (X : L.Obj) : T.External := .ofLim S.ultraT X

variable (c : I → Pick G ι) (E : T.External)

/-- Word mask reading at a link not necessarily default. -/
def Read {y} (l : s.look.Link (P.base I E) y) (F : s.B.Form y) : Prop :=
  S.B.Reading (S.σ.wordMask S.spool c E) (S.spool.linkRaw I E) l F

theorem read_coat (I : Idx) [Nonempty I] (x : QCol I) (E : T.External) :
    S.Read (plains .ver x) E (s.look.root _) (S.reactor.coat I E.lim x) :=
  (S.read_base I x).tensAlong (S.read_coeff E)

section
variable {S c E} {y : s.B.G.Obj}
variable {l : s.look.Link (P.base I E) y} {F : s.B.Form y}

theorem Read.reading (h : S.Read c E l F) :
    S.B.Reading (S.σ.wordMask S.spool c E) (S.spool.linkRaw I E) l F := h

theorem Read.neutral (h : S.Read c E l F) : F.Neutral :=
  h.reading.neutral (S.light c E)

theorem Read.located {n} {j : s.old.Link (P.base I E) n} {k : s.view.Link n y}
    {x : QCol I} (h : S.Read (plains .ver x) E (k.comp j) F) :
    Located (k.comp j) k.defect F.D :=
  h.reading.located (S.light ..)
    (S.basic.pure_wordMask S.spool _ _ (fun _ => rfl))

end

variable {f : Facet}

/-- Credited at pure probes with no rotations. -/
def Pass (x : QCol I) (E : T.External) {y} (l : s.look.Link (P.base I E) y)
    (r : s.toScreen.Rep f y) : Prop :=
  S.B.Credit (S.σ.wordMask S.spool (plains f x) E) (S.spool.linkRaw I E) l r

theorem passes (x : QCol I) (E : T.External) (f : Facet) {y}
    (l : s.look.Link (P.base I E) y) :
    ∃ r : s.toScreen.Rep f y, S.Pass x E l r :=
  Board.Good.supply (S.light (plains f x) E)
    (S.basic.pure_wordMask S.spool (plains f x) E (fun _ => rfl)) _ _

theorem pass_blank (I : Idx) (E : T.External) (f : Facet) :
    S.Pass (0 : QCol I) E (s.look.root _) ((s.neut f (s.old.obj (P.base I E))).rebase (.refl _)) := by
  rw [Pass, S.basic.zero_wordMask]
  exact Board.Good.blank ..

variable {S E} {y : s.B.G.Obj} {l : s.look.Link (P.base I E) y}
variable {x : QCol I} {r : s.toScreen.Rep f y}

namespace Pass
variable (h : S.Pass x E l r)
include h

theorem credit :
    S.B.Credit (S.σ.wordMask S.spool (plains f x) E) (S.spool.linkRaw I E) l r := h

theorem valid : ∃ b, r.Valid b := h.credit.valid

theorem read : S.Read (plains f x) E l (r.form 1) :=
  h.credit.reading (S.light ..).good

theorem rotate (z : f.Zs ι G) :
    S.Read (fun k => (plains f x k).tr z.vv) E l (r.form z) := by
  rw [Read, ← S.basic.tr_wordMask]
  exact h.credit.rotate z

theorem witness_of_lift {u : (P.base I E).Cut}
    (hr : (r.form 1).D.reg (l.cut u))
    (hl : Liftable s.u (S.spool.linkRaw I E) (S.σ.word S.spool (plains f x) E)
      f u ((r.form 1).D.d (l.cut u))) :
    r.Witness (l.cut u) :=
  h.credit.witness (S.light ..) (S.basic.pure_wordMask S.spool _ _ (fun _ => rfl)) hr hl

end Pass
end Darkroom
end OAI.NumberTheory.BSD.C10

/-!
## Projecting the profile

A darkroom realizes the profile by having as simultaneous readings:

* horizontal models for the vertical profile's probes,
* enough lifts for witnesses on all regular cuts (at untranslated pure probes),
* prefix comparisons against the requested defect (again at pure probes).

Here `x` is both a fixed actual probe and its limit when we use plain
picks. Horizontal models allow any combinations of picks, with only the
limiting probe entering. In particular all our assertions are available with
arbitrary easels or columns, after exercising the block and copies operations.
-/

namespace OAI.NumberTheory.BSD.C10.Darkroom

open ShaFiniteness Stage C11

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {L : Stage} [L.Tensor]
variable {s : D.Shop ι} {forget : ι → Ind}
variable {T : Transport (fun _ : Ind => A.A.N) L} [T.Exact] [T.Monoidal]
variable {P : Carrier L s.M}

variable (S : Darkroom A s forget T P) (π : P.Profile)

structure Projects : Prop where
  horizontal {I : Idx} [Nonempty I] {E : T.External} {c : I → Pick G ι}
      {y} {l : s.look.Link (P.base I E) y} {F} :
    S.Read c E l F →
    Horizontal (π.D I E.lim) (π.W I E.lim) (probes c s.u) l.cut F.D
  witness {I : Idx} [Nonempty I] {E : T.External} {f} {x : QCol I}
      {y} {l : s.look.Link (P.base I E) y} {r : s.toScreen.Rep f y} :
    S.Pass x E l r → ∀ u, (π.D I E.lim).reg u → r.Witness (l.cut u)
  sketch {I : Idx} [Nonempty I] {E : T.External} {x : QCol I}
      {n y} {j : s.old.Link (P.base I E) n} {k : s.view.Link n y} {H V} :
    S.Read (plains .hor x) E (k.comp j) H → S.Read (plains .ver x) E (k.comp j) V →
    Sketch (π.D I E.lim).reg (k.comp j).cut k.defect H.D V.D

end OAI.NumberTheory.BSD.C10.Darkroom

/-!
## Coherent rewiring of scan masks
-/

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {A : Deck G}

theorem Mask.via_symm {ι : Type} {X Y : ι → A.A.N.Obj} {K : Mask A X} {L : Mask A Y}
    {v : ∀ i, X i ≅ₒ Y i} (h : K.via v = L) : L.via (fun i => (v i).symm) = K := by
  rw [← h]
  exact Mask.ext fun i j => (K i j).via_symm_hom (v i)

namespace Scan

open scoped ShaFiniteness.Stage.Transport.External

variable {ι : Type} {L M : Stage} [L.Tensor] [M.Tensor]
  {P : Carrier L M} {T : Transport (fun _ : Ind => A.A.N) L}
  {U : Transport (fun _ : ι => A.A.N) M} {forget : ι → Ind}
variable (S : Spool forget T P U) (σ : Scan A S.piece)
variable {I J : Idx}

theorem via_powBraid (e : I ≃ J) (c : J → Pick G ι) :
    (σ.powerMask S (c ∘ e)).via (S.powBraid I J e) = σ.powerMask S c :=
  Mask.ext fun i j => Mold.via_tensorEquiv (fun k => σ.one (c k) i j) e

variable (c : I → Pick G ι) (d : J → Pick G ι)

theorem via_powBlock :
    ((σ.powerMask S c).tens (σ.powerMask S d)).via (S.powBlock I J) =
      σ.powerMask S (I := I.sum J) (Sum.elim c d) :=
  Mask.via_symm (Mask.ext fun i j =>
    Mold.via_tensorSum (fun k => σ.one ((Sum.elim c d) k) i j))

variable (E E' : T.External)

theorem via_rawPiIso_symm (κ : Type) [Finite κ] :
    ((σ.wordMask S c E).copies κ).via
        (fun i => (S.rawPiIso I (fun _ : κ => E) i).symm) =
      σ.wordMask S c (T.pi (fun _ => E)) := by
  rw [wordMask_eq, wordMask_eq]
  refine Mask.via_symm (Mask.ext fun i j => ?_)
  have h := Mold.via_tensPi (σ.powerMask S c i j) (.blank A (E.fin (forget i))) κ
  rw [Mold.copies_blank] at h
  exact h

theorem via_rawBlock [T.Monoidal] :
    ((σ.wordMask S c E).tens (σ.wordMask S d E')).via (S.rawBlock I J E E') =
      σ.wordMask S (I := I.sum J) (Sum.elim c d) (E ⊗ₓ E') := by
  rw [wordMask_eq, wordMask_eq, wordMask_eq, ← via_powBlock]
  refine Mask.ext fun i j => ?_
  simp only [Mask.via_apply, Mask.tens_apply, Mask.blank_apply, Spool.rawBlock,
    Iso.trans_hom, Mold.via_comp]
  rw [Mold.via_interchange, Iso.tens_hom, Mold.via_tens, Iso.refl_hom, Mold.via_id,
    Mold.blank_tens_blank]
  rfl

end Scan
end OAI.NumberTheory.BSD.C10

/-!
## Coherence for darkroom readings

Vary the external by tensor product for blocks, pi for copies.
This avoids any need to appeal to essential uniqueness of the
realizations. We relate raw masks by explicit braids irrespective of
what probes have been used.
-/

namespace OAI.NumberTheory.BSD.C10.Darkroom

open ShaFiniteness Stage
open scoped ShaFiniteness.Stage.Transport.External

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {L : Stage} [L.Tensor]
variable {s : D.Shop ι} {forget : ι → Ind}
variable {T : Transport (fun _ : Ind => A.A.N) L} [T.Exact] [T.Monoidal]
variable {P : Carrier L s.M}

variable (S : Darkroom A s forget T P)

theorem valid : S.reactor.Valid := by
  apply Carrier.reactor₂_valid
  constructor
  · intro I _ x
    exact (S.read_base I x).neutral (S.basic.light_powerMask S.spool _)
  · intro I J _ _ e y
    refine Board.Good.uniq ?_ (S.read_base J y) (S.basic.light_powerMask S.spool _)
    exact (S.read_base I (y.submatrix e id)).via_root
      (S.spool.rel_powBraid I J e) (S.σ.via_powBraid S.spool e (plains .ver y))
  · intro I J _ _ x y
    refine Board.Good.uniq ?_ (S.read_base (I.sum J) (Matrix.fromRows x y))
      (S.basic.light_powerMask S.spool _)
    refine ((S.read_base I x).tensAlong (S.read_base J y)).via_root
      (S.spool.rel_powBlock I J) ?_
    rw [plains_fromRows]
    exact S.σ.via_powBlock ..

variable {S}
variable {I J : Idx} {E E' : T.External}
variable {c : I → Pick G ι} {d : J → Pick G ι}
variable {y y' : s.B.G.Obj} {l : s.look.Link (P.base I E) y} {l' : s.look.Link (P.base J E') y'}

private theorem rel_pre {x x' : s.M.Obj} (l : s.look.Link x y) (e : x ≅ₒ x') :
    l.relIso (l.pre e.symm) e (.refl _) := by
  simpa only [Obj.Iso.symm_symm, Obj.Iso.symm_refl] using (l.rel_pre e.symm).symm

private theorem rel_pre' {x x' : s.M.Obj} (l : s.look.Link x y) (e : x' ≅ₒ x) :
    l.relIso (l.pre e) e.symm (.refl _) := by
  simpa only [Obj.Iso.symm_refl] using (l.rel_pre e).symm

theorem Read.block {F F'} (h : S.Read c E l F) (h' : S.Read d E' l' F') :
    S.Read (I := I.sum J) (Sum.elim c d) (E ⊗ₓ E')
      ((l.tens l').pre (P.block I J E.lim E'.lim).symm) (F.tens F') :=
  (h.reading.tens h'.reading).via_same
    (S.compat.rel_rawBlock S.monoidal ..)
    (rel_pre ..) (S.σ.via_rawBlock ..)

theorem Read.copies {F} (h : S.Read c E l F) (κ : Type) [Finite κ] :
    S.Read c (T.pi (fun _ : κ => E))
      ((AddFun.Link.pi (fun _ : κ => l)).pre (P.piIso I (fun _ => E.lim))) (F.copies κ) :=
  (h.reading.copies κ).via_same
    (S.compat.rel_rawPiIso I (fun _ : κ => E)).symm
    (rel_pre' ..) (S.σ.via_rawPiIso_symm ..)

variable {f : Facet} {x : QCol I} {x' : QCol J}
variable {r : s.toScreen.Rep f y} {r' : s.toScreen.Rep f y'}

theorem Pass.block (h : S.Pass x E l r) (h' : S.Pass x' E' l' r') :
    S.Pass (I := I.sum J) (Matrix.fromRows x x') (E ⊗ₓ E')
      ((l.tens l').pre (P.block I J E.lim E'.lim).symm) (r.tens r') := by
  rw [Pass, plains_fromRows]
  exact (h.credit.tens_credit h'.credit).via
    (S.compat.rel_rawBlock S.monoidal ..)
    (rel_pre ..) (S.σ.via_rawBlock ..)

theorem Pass.copies (h : S.Pass x E l r) (κ : Type) [Finite κ] :
    S.Pass x (T.pi (fun _ : κ => E))
      ((AddFun.Link.pi (fun _ : κ => l)).pre (P.piIso I (fun _ => E.lim)))
      (.pi (fun _ : κ => r)) :=
  (h.credit.copies_credit κ).via
    (S.compat.rel_rawPiIso I (fun _ : κ => E)).symm
    (rel_pre' ..) (S.σ.via_rawPiIso_symm ..)

end OAI.NumberTheory.BSD.C10.Darkroom
