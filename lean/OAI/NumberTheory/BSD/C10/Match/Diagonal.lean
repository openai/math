module
public import OAI.NumberTheory.BSD.C10.Match.SpliceMass
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Diagonal mass calculation

Ribbon induction carried out with an external coefficient.
The mass of any ribbon at a diagonal argument, on the legal domain,
factors as the product of pair masses up to spectator volume.
The full germ for each number of pairs is therefore known on
these restrictions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} (s : PairSeed e)
    {P Q : Type} {I J : Idx} {E F : e.External}

theorem Ribbon.Sends.refl {C : Stage} [C.Tensor] [Slot.Core C] {X Y : C.Obj}
    {P I : Type} (d : Ribbon X Y P I) :
    d.Sends d (.refl _) (.refl _) (.id _) where
  order _ _ := rfl
  atPair _ := Slot.id_comp _

namespace PairSeed

/-- Ribbon induction, external version. -/
theorem build
    (M : ∀ {P : Type} [Fintype P] [DecidableEq P] (I : Idx) [Nonempty I] (E : e.External),
      Ribbon s.duo.lim E.lim P I → Prop)
    (base : M (.of Bool) s.duo (.atom _))
    (tens : ∀ {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      {I J : Idx} [Nonempty I] [Nonempty J] {E F : e.External}
      {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J},
        M I E d → M J F d' → M (I.sum J) (E ⊗ₓ F) (d.append d'))
    (send : ∀ {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      {I J : Idx} [Nonempty I] [Nonempty J] {E F : e.External}
      {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J}
      {f u p},
        M I E d → d.Sends d' f u p → M J F d')
    [Fintype P] [DecidableEq P] [Nonempty I]
    (d : Ribbon s.duo.lim E.lim P I) :
    M I E d := by
  suffices M I (.ofLim e.ultra E.lim) d from send this (.refl _)
  refine d.build (fun {_ I} _ _ _ _ _ {X} => M (.of I) (.ofLim e.ultra X)) ?_ ?_ ?_
  · exact send base (.refl _)
  · intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h'
    exact send (tens h h') (.refl _)
  · intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hd
    exact send h hd

def tiny : ℝ := s.mass s.pair 0

abbrev shelf (P : Type) [Finite P] : e.External :=
  .ofLim e.ultra (Ribbon.stack s.duo.lim P)

def batch (P : Type) [Fintype P] [DecidableEq P] :
    s.Program (.of (P × Bool)) (s.shelf P) :=
  s.prog _ _ (Ribbon.standard _ _)

variable {s} (h : s.Core)
include h

theorem Core.vol_duo : s.duo.lim.vol = 1 :=
  (TensorVol.vol_tens ..).trans (by rw [h.vol_S, one_mul])

theorem Core.vol_shelf (P : Type) [Fintype P] :
    (s.shelf P).lim.vol = 1 :=
  (Obj.vol_tensor (fun _ : P => s.duo.lim)).trans (by simp only [h.vol_duo, Finset.prod_const_one])

variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem Core.tiny_pos : 0 < s.tiny := h.mass_pos

omit [DecidableEq Q] in
theorem Core.mass_prog (d : Ribbon s.duo.lim E.lim Q I) (f : P ≃ Q)
    {Z : QHerm I} (hZ : (s.root.pow I).Legal Z) :
    s.mass (s.prog I E d) Z =
      s.mass (s.batch P) (Z.submatrix ((f.prodCongr (.refl _)).trans d.order)) * E.lim.vol := by
  obtain ⟨p,hp⟩ := d.from_standard f
  have hv : E.lim.vol = p.aux.vol :=
    p.vol.trans (show (s.shelf P).lim.vol * p.aux.vol = _ by rw [h.vol_shelf, one_mul])
  rw [hv]
  exact s.mass_sends (E := s.shelf P) hp hZ

theorem Core.mass_batch_reindex (f : P ≃ Q) {Z : QHerm (Q × Bool)}
    (hZ : (s.root.pow (.of (Q × Bool))).Legal Z) :
    s.mass (s.batch Q) Z = s.mass (s.batch P) (Z.submatrix (f.prodCongr (.refl _))) := by
  rw [batch, h.mass_prog _ f hZ, h.vol_shelf, mul_one]
  rfl

open QHerm

omit h [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] in
private theorem legal_diag (s : PairSeed e) {z : J → ℝ}
    (hz : (s.root.pow J).Legal (diagonal z)) (I : Idx) (u : I ↪ J) :
    (s.root.pow I).Legal (diagonal (z ∘ u)) := by
  rw [← submatrix_diagonal z u u.injective]
  exact (s.root.aligned_inj I J u).legal_sub hz

theorem Core.mass_diagonal [Nonempty I]
    (d : Ribbon s.duo.lim E.lim P I) :
    ∀ (z : I → ℝ), (s.root.pow I).Legal (diagonal z) →
    s.mass (s.prog I E d) (diagonal z) =
      (∏ i, s.mass s.pair (diagonal (z ∘ d.sites i))) * E.lim.vol := by
  refine s.build (fun {_} _ _ I _ E d => ∀ (z : I → ℝ), (s.root.pow I).Legal (diagonal z) →
    s.mass (s.prog I E d) (diagonal z) =
      (∏ i, s.mass s.pair (diagonal (z ∘ d.sites i))) * E.lim.vol) ?_ ?_ ?_ d
  · intro z _
    rw [mass_atom, h.vol_duo, mul_one, Fintype.prod_unique]
    rfl
  · intros P Q _ _ _ _ I J _ _ E F d d' hd hd' z hz
    have h₁ := legal_diag s hz I .inl
    have h₂ := legal_diag s hz J .inr
    have hz' : diagonal z =
        (diagonal (z ∘ Function.Embedding.inl)).block 0 (diagonal (z ∘ Function.Embedding.inr)) := by
      rw [block_diagonal]
      exact congrArg diagonal (funext (fun i => by cases i <;> rfl))
    rw [hz', mass_append _ _ _ h₁ h₂, hd _ h₁, hd' _ h₂, mul_mul_mul_comm,
      Fintype.prod_sum_type, ← TensorVol.vol_tens]
    rfl
  · intros P Q _ _ _ _ I J _ _ E F d d' f u p hd hs z hz
    rw [mass_sends s hs hz, submatrix_diagonal z u u.injective,
      hd (z ∘ u) (legal_diag s hz I u.toEmbedding), mul_assoc, ← p.vol]
    refine congrArg (· * _) (Fintype.prod_equiv f _ _ fun i => ?_)
    rw [← hs.sites]
    rfl

theorem Core.mass_batch_diagonal [Nonempty P] (z : P × Bool → ℝ)
    (hz : (s.root.pow (.of (P × Bool))).Legal (diagonal z)) :
    s.mass (s.batch P) (diagonal z) =
      ∏ i : P, s.mass s.pair (diagonal fun b => z (i,b)) := by
  rw [batch, h.mass_diagonal (E := s.shelf P) (I := .of (P × Bool)) _ z hz, h.vol_shelf, mul_one]
  rfl

end PairSeed
end OAI.NumberTheory.BSD.C10

end

/-!
# Vertical realization of ribbon programs

The defining feature we need of the vertical carrier, on formulas
lifted from the sites of the seed, is that it preserves lattice, length,
push and coefficient actions. We package this as a `Reader`.

We prove it realizes the endpoint formulas as the intervals of the layout.
An important step for juxtaposition concerns the simultaneous permanent
kernel. This is seen by the reader as the appropriate join: that is proved
by comparing ranks (at zero) in separated models. So this argument does
not require a special splitting of vertical realizations themselves.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.PairSeed

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} {M : Stage} [M.Tensor]

structure Reader (s : PairSeed e) (c : Carrier e.L M) where
  read {I E} : BoundedLatticeHom (s.Screen I E) (c.cube I E.lim).Cut
  len_read {I E} (t : s.Screen I E) :
    len (read t) = (s.root.pow I).rho 0 t
  read_hop {I J : Idx} {E F : e.External} (u : I ↪ J) (p : Slot E.lim F.lim) (t : s.Screen I E) :
    read (s.hop u p t : s.Screen J F) = (c.slot I J u p).cut (read t)
  read_map {I} {E F : e.External} (f : E.lim ⟶ₒ F.lim) (t : s.Screen I E) :
    read (t.mapLim f : s.Screen I F) = (c.map I f).map (read t)

namespace Reader
variable {s : PairSeed e} {c : Carrier e.L M} (r : s.Reader c)
    {I J : Idx} {E F : e.External}

@[simps]
def frame (t : s.Program I E) : Span (c.cube I E.lim) where
  lo := r.read (s.bot t)
  hi := r.read (s.top t)
  le := OrderHomClass.monotone r.read (s.bot_le_top t)

theorem frame_eq (t : s.Program I E) :
    r.frame t = .clip (r.read (s.ker I E)) (r.read (s.top t)) :=
  Span.ext (map_inf r.read _ _) rfl

theorem vol_frame (t : s.Program I E) :
    (r.frame t).obj.vol = s.mass t 0 := by
  rw [Span.vol, frame_lo, frame_hi, len_read, len_read, mass]

variable [M.Full]

private theorem read_eq {t t' : s.Screen I E}
    (h : (s.root.pow I).rho 0 t = (s.root.pow I).rho 0 t')
    (h' : (s.root.pow I).rho 0 (t ⊓ t') = (s.root.pow I).rho 0 t) :
    r.read t = r.read t' := by
  exact (eq_of_len_eq (OrderHomClass.monotone r.read inf_le_left)
    ((r.len_read _).trans (h'.trans (r.len_read _).symm))).symm.trans
    (eq_of_len_eq (OrderHomClass.monotone r.read inf_le_right)
      ((r.len_read _).trans ((h'.trans h).trans (r.len_read _).symm)))

set_option backward.isDefEq.respectTransparency false in
theorem read_peek {t t' : s.Screen I E}
    (h : ∀ {C} (g : (s.root.pow I).cfg.Hom C), t.peek g = t'.peek g) :
    r.read t = r.read t' := by
  refine r.read_eq (XStage.rho_peek _ h _) (XStage.rho_peek _ (fun g => ?_) _)
  exact inf_eq_left.mpr (h g).le

theorem frame_atom :
    r.frame (s.prog (.of Bool) s.duo (Ribbon.atom _)) = r.frame s.pair :=
  Span.ext (r.read_peek s.peek_atom_bot) (r.read_peek s.peek_atom_top)

variable {P Q : Type} [Fintype P] [Fintype Q]

theorem frame_sends [FormulaLaws] [e.Coherent]
    {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J}
    {f u p} (h : d.Sends d' f u p) :
    (r.frame (s.prog I E d)).cyl (c.slot I J u.toEmbedding p) =
      r.frame (s.prog J F d') :=
  Span.ext
    ((r.read_hop _ _ _).symm.trans (r.read_peek (s.peek_sends_bot h)))
    ((r.read_hop _ _ _).symm.trans (r.read_peek (s.peek_sends_top h)))

section
variable {R : Type} [Fintype R]

theorem read_crowd {Y : R → e.External} (d : Direct E.lim (fun i => (Y i).lim))
    (t : ∀ i, s.Screen I (Y i)) :
    r.read (Formula.crowd E d t) =
      (d.map (c.functor I)).cut (fun i => r.read (t i)) := by
  rw [Formula.crowd, map_finset_sup, Finset.sup_univ_eq_iSup]
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [iSup_le_iff, Direct.cut_le]
  exact forall_congr' fun i => by rw [Function.comp_apply, read_map]; rfl

theorem frame_panel [FormulaLaws] [e.Coherent] (d : Layout s.duo.lim E.lim R P I) :
    r.frame (s.panel I E d) = .direct (d.directCube c) (fun i => r.frame (s.stripe I E d i)) := by
  refine Span.ext ((r.read_peek (s.peek_bot_panel I E d)).trans (r.read_crowd ..)) ?_
  rw [frame_hi, top_panel]
  exact r.read_crowd ..

end

variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]

theorem read_splice {t t' : s.Screen (I.sum J) E}
    (h : ∀ {A B C g l r}, @Splice e A B C s I J g l r → t.peek g = t'.peek g) :
    r.read t = r.read t' :=
  r.read_eq (s.rho_splice h) (s.rho_splice fun z => inf_eq_left.mpr (h z).le)

set_option backward.isDefEq.respectTransparency false in
theorem read_ker_sum (I J : Idx) (E F : e.External) :
    r.read (s.ker (I.sum J) (E ⊗ₓ F)) =
      (c.slot I _ .inl (.left E.lim F.lim)).cut (r.read (s.ker I E)) ⊔
      (c.slot J _ .inr (.right E.lim F.lim)).cut (r.read (s.ker J F)) := by
  rw [← read_hop (F := E ⊗ₓ F), ← read_hop (F := E ⊗ₓ F)]
  refine Eq.trans ?_ (r.read.map_sup' _ _)
  exact r.read_splice (fun z => z.peek_kernel ..)

variable [M.TensorVol] [M.TensorFlat] [CubeAPI]

set_option backward.isDefEq.respectTransparency false in
theorem frame_append (d : Ribbon s.duo.lim E.lim P I) (d' : Ribbon s.duo.lim F.lim Q J) :
    r.frame (s.prog (I.sum J) (E ⊗ₓ F) (d.append d')) =
      ((r.frame (s.prog I E d)).tens (r.frame (s.prog J F d'))).map (c.block I J _ _).hom := by
  have ht :
      r.read (s.top (s.prog (I.sum J) (E ⊗ₓ F) (d.append d'))) =
        (c.slot I _ .inl (.left E.lim F.lim)).cut (r.read (s.top (s.prog I E d))) ⊓
        (c.slot J _ .inr (.right E.lim F.lim)).cut (r.read (s.top (s.prog J F d'))) := by
    rw [← read_hop (F := E ⊗ₓ F), ← read_hop (F := E ⊗ₓ F)]
    refine Eq.trans ?_ (r.read.map_inf' _ _)
    exact r.read_peek (s.peek_append_top d d')
  rw [frame_eq, frame_eq, frame_eq, Span.tens_clip, ← Span.cyl_iso, Span.cyl_clip,
    read_ker_sum, ht, c.ops.slot_block_left, c.ops.slot_block_right]
  simp only [Slot.comp_cut, Slot.left_cut, Slot.right_cut, ← Slot.cut_sup, ← Slot.cut_inf,
    ← Cut.tens_eq_inf]
  rfl

variable [DecidableEq P] [Nonempty I]

theorem frame_prog (d : Ribbon s.duo.lim E.lim P I) :
    r.frame (s.prog I E d) = d.interval c (r.frame s.pair) := by
  refine s.build (fun {_} _ _ I _ E d =>
    r.frame (s.prog I E d) = d.interval c (r.frame s.pair)) ?_ ?_ ?_ d
  · rw [frame_atom, Ribbon.atom_interval c c.ops]
  · intros P Q _ _ _ _ I J _ _ E F d d' hd hd'
    rw [frame_append, hd, hd', Ribbon.append_interval c c.ops]
  · intros P Q _ _ _ _ I J _ _ E F d d' f u p hd hs
    rw [← r.frame_sends hs, hd]
    exact hs.interval c c.ops _

theorem frame_layout {R : Type} [Fintype R] (d : Layout s.duo.lim E.lim R P I) :
    r.frame (s.panel I E d) = d.interval c (r.frame s.pair) := by
  rw [frame_panel, Layout.interval]
  exact congrArg _ (funext fun i => r.frame_prog (E := s.part I E d i) (I := I) (d.ribbon i))

end Reader
end OAI.NumberTheory.BSD.C10.PairSeed
