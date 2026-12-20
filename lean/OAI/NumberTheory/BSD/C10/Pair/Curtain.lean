module
public import OAI.NumberTheory.BSD.C10.Pair.Glue
public import OAI.NumberTheory.BSD.C10.Sec.Actual
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.C10.Sec.Carrier

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Obj Function

variable {G : PhaseGroup} {D : Deck G}

/-- A carrier for detached vertices with its exit quotient. -/
structure Curtain (p : Player D) (ι : Type) [Finite ι] where
  X : D.A.N.Obj
  w : ι → ℝ
  q : ι → Portion
  cyl (i) : (p.T.tape (w i)).Cut → (D.A.nG.obj X).Cut
  valid : Arena.Valid p.T w (D.A.nb X) cyl
  Y : D.A.N.Obj
  take : X ⟶ₒ Y
  surj : Surjective take
  kernel : (D.A.nG.map take).ker = ⨆ i, cyl i (p.M.mask _ (q i))

variable {p : Player D} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

namespace Curtain
variable (c : Curtain p ι)

abbrev arena : Arena p.T ι :=
  ⟨c.w, D.A.nb c.X, c.cyl, c.valid⟩

abbrev base := D.A.nG.obj c.X
abbrev out := D.A.nG.obj c.Y
abbrev π : c.base ⟶ₒ c.out := D.A.nG.map c.take

theorem onto : Surjective c.π := D.A.nG.map_surjective c.surj

@[implicit_reducible] def pair (d : Curtain p κ) : Curtain p (ι ⊕ κ) where
  X := c.X ⊗ₒ d.X
  w := Sum.elim c.w d.w
  q := Sum.elim c.q d.q
  cyl := (c.arena.pair d.arena).cyl
  valid := (c.arena.pair d.arena).valid
  Y := c.Y ⊗ₒ d.Y
  take := c.take ⊗ₕ d.take
  surj := Hom.tens_surjective c.surj d.surj
  kernel := by
    rw [D.A.nG_map_tens, Hom.ker_tens, c.kernel, d.kernel,
      Cut.cross, Cut.iSup_tens, Cut.tens_iSup]
    rw [iSup_sum]
    rfl

theorem pair_π (d : Curtain p κ) : (c.pair d).π = c.π ⊗ₕ d.π :=
  D.A.nG_map_tens _ _

@[implicit_reducible] def pull (e : κ ≃ ι) : Curtain p κ where
  X := c.X
  w := c.w ∘ e
  q := c.q ∘ e
  cyl i := c.cyl (e i)
  valid := .pull c.valid e
  Y := c.Y
  take := c.take
  surj := c.surj
  kernel := by rw [c.kernel]; exact (e.surjective.iSup_comp _).symm

variable (a : Arena p.T α)
open Layout

abbrev dispatch := a.X.fiber.id ⊗ₕ c.π

theorem send : Surjective (c.dispatch a) :=
  Hom.tens_surjective surjective_id c.onto

theorem ker_dispatch [Fintype α] [Fintype ι] :
    (c.dispatch a).ker = veil p (a.pair c.arena) c.q := by
  rw [dispatch, Hom.ker_tens, Hom.ker_id, Cut.cross, Cut.bot_tens, bot_sup_eq,
    π, c.kernel, Cut.tens_iSup]
  rfl

abbrev letters (B : WGraph (α ⊕ ι)) :=
  (a.pair c.arena).sec (B.profile G)

def read (B : WGraph (α ⊕ ι)) : (a.X.fiber ⊗ₒ c.out).Cut :=
  (c.dispatch a).map (c.letters a B)

theorem pull_read (B : WGraph (α ⊕ ι)) (e : κ ≃ ι) :
    (c.pull e).read a (B.sub (Sum.map id e)) = c.read a B := by
  unfold read
  let j : (a.pair (c.pull e).arena).Iso ((a.pair c.arena).pull
      (Equiv.sumCongr (.refl _) e)) := {
    width := by funext i; cases i <;> rfl
    e := .refl _
    map_cyl := by rintro (_|_) u <;> simp <;> rfl }
  have h := j.map_sec ((B.sub (Sum.map id e)).profile G)
  simp [j] at h
  refine congrArg (c.dispatch a).map (h.trans ?_)
  exact (a.pair c.arena).pull_sec (Equiv.sumCongr (.refl _) e) (B.profile G)

variable {c} {d : Curtain p ι}

theorem letters_iso (j : c.arena.Iso d.arena) (B : WGraph (α ⊕ ι)) :
    (a.X.fiber.id ⊗ₕ j.e.fiber.hom).map (c.letters a B) = d.letters a B := by
  refine (a.pair c.arena).map_sec (a.pair d.arena)
    (show (a.pair c.arena).X.Cut ≃o (a.pair d.arena).X.Cut from
      ((Iso.refl a.X.fiber).tens j.e.fiber).cut) ?_ _
  rintro (i|i) u
  · rw [Arena.pair_K_l, Arena.pair_K_l, Iso.cut_eq_map,
      Iso.tens_hom, Iso.refl_hom, Hom.map_tens, Hom.id_map,
      ← Iso.cut_eq_map, map_top]
  · rw [Arena.pair_K_r, Arena.pair_K_r, Iso.cut_eq_map,
      Iso.tens_hom, Iso.refl_hom, Hom.map_tens, Hom.id_map,
      ← Iso.cut_eq_map, j.map_K]

theorem kernel_iso (j : c.arena.Iso d.arena) (hq : c.q = d.q) :
    c.π.ker = (d.π ∘ₒ j.e.fiber.hom).ker := by
  rw [Hom.ker_comp, Iso.comap_eq_cut]
  apply j.e.fiber.cut.injective
  rw [Iso.cut_symm_cut, π, π, c.kernel, d.kernel, hq, map_iSup]
  exact iSup_congr fun i => j.map_cyl i (fun w => p.M.mask w (d.q i))

theorem cut_injective {X : D.A.N.Obj} : Injective (D.A.nG.cut (X := X)) :=
  fun _ _ h => le_antisymm (D.A.nG.cut_le_cut.mp h.le) (D.A.nG.cut_le_cut.mp h.ge)

theorem align [ArenaAPI] (B : WGraph (α ⊕ ι)) (hw : c.w = d.w) (hq : c.q = d.q) :
    ∃ k : c.Y ≅ₒ d.Y,
      (a.X.fiber.id ⊗ₕ D.A.nG.map k.hom).map (c.read a B) = d.read a B := by
  obtain ⟨j⟩ := c.arena.exists_iso d.arena hw
  let r := D.A.ofNbIso c.X d.X j.e
  have hker : c.take.ker = (d.take ∘ₒ r.hom).ker := by
    apply cut_injective
    rw [AddFun.cut_ker, AddFun.cut_ker, AddFun.map_comp]
    exact kernel_iso j hq
  obtain ⟨k,hk⟩ := Factor.epiIso c.surj (d.surj.comp r.surjective) hker
  replace hk : D.A.nG.map k.hom ∘ₒ c.π = d.π ∘ₒ j.e.fiber.hom := by
    rw [π, ← AddFun.map_comp, hk, AddFun.map_comp]
    rfl
  refine ⟨k, ?_⟩
  rw [read, read, dispatch, dispatch, ← letters_iso a j,
    ← Hom.comp_map, ← Hom.comp_map, Hom.tens_comp_tens, Hom.tens_comp_tens, hk]

end Curtain

namespace Raw
variable (A : Actual D) [A.Genuine]
variable {P : Pack palette} {c d : Cfg} (f : Face c d P) (x : Exit P) (i : Ind)

@[implicit_reducible] def curtain : Curtain A.player (P.Node (spanN i)) where
  X := A.player.outCabin P i
  w := P.width A.engine.a i
  q := x.portion A.engine.a
  cyl := (A.player.outArena P i).cyl
  valid := (A.player.outArena P i).valid
  Y := (A.engine.out x).fin i
  take := A.take x i
  surj := A.take_surjective x i
  kernel := A.ker_take x i

abbrev scene :=
  (d.graph A.engine.a i).sub (f.nodePartition _).equiv

abbrev source (c : Cfg) := A.player.secArena c i
abbrev via (c : Cfg) := D.A.nG.map (A.embed c i)

theorem image :
    D.A.nG.cut ((A.engine.exit f x).fin i).range =
      (via A i c ⊗ₕ (curtain A x i).out.id).comap
        ((curtain A x i).read (source A i c) (scene A f i)) := by
  let k := D.A.nG.map (A.embed c i ⊗ₕ ((A.engine.out x).fin i).id)
  have hk : Injective k :=
    D.A.nG.map_injective (Hom.tens_injective (A.embed_injective ..) injective_id)
  rw [AddFun.cut_range, ← Hom.comap_map_of_injective hk (D.A.nG.map _).range]
  unfold k
  rw [← Hom.range_comp, ← AddFun.map_comp, A.embed_exit, AddFun.map_comp, AddFun.map_comp,
    Hom.range_comp, Hom.range_comp, A.range_embed,
    D.A.nG_map_tens, D.A.nG.map_id, D.A.nG_map_tens, D.A.nG.map_id]
  exact congrArg _ (congrArg _ (A.player.splice_stamp ..))

end Raw

theorem through {C : Stage} [C.Tensor] {X X' Y Z : C.Obj}
    (f : X' ⟶ₒ X) (r : Y ≅ₒ Z) (U : (X ⊗ₒ Y).Cut) :
    (f ⊗ₕ Z.id).comap ((X.id ⊗ₕ r.hom).map U) =
      (X'.id ⊗ₕ r.hom).map ((f ⊗ₕ Y.id).comap U) := by
  have h {A : C.Obj} (V : (A ⊗ₒ Y).Cut) :
      (A.id ⊗ₕ r.hom).map V = (A.id ⊗ₕ r.symm.hom).comap V := by
    change ((Iso.refl A).tens r).cut V = ((Iso.refl A).tens r.symm).hom.comap V
    rw [Iso.comap_eq_cut, Iso.tens_symm, Iso.symm_symm, Iso.symm_refl]
  rw [h, h, ← Hom.comp_comap, ← Hom.comp_comap, Hom.tens_comp_tens, Hom.tens_comp_tens]
  simp

namespace Curtain

variable (c : Curtain p ι) (a : Arena p.T α) {X : D.A.G.Obj}
variable (f : X ⟶ₒ a.X.fiber)

def via (B : WGraph (α ⊕ ι)) : (X ⊗ₒ c.out).Cut :=
  (f ⊗ₕ c.out.id).comap (c.read a B)

theorem pull_via (B : WGraph (α ⊕ ι)) (e : κ ≃ ι) :
    (c.pull e).via a f (B.sub (Sum.map id e)) = c.via a f B := by
  rw [via, via, pull_read]
  rfl

theorem align_via [ArenaAPI] (d : Curtain p ι) (B : WGraph (α ⊕ ι))
    (hw : c.w = d.w) (hq : c.q = d.q) :
    ∃ k : c.Y ≅ₒ d.Y,
      (X.id ⊗ₕ D.A.nG.map k.hom).map (c.via a f B) = d.via a f B := by
  obtain ⟨k,hk⟩ := align a B hw hq
  refine ⟨k, ?_⟩
  rw [via, via, ← hk]
  exact (through f (D.A.nG.mapIso k) _).symm

end Curtain
end OAI.NumberTheory.BSD.C10.Pair
