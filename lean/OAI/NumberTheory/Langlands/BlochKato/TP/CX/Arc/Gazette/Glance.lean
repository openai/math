module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Eject

/-!
# A second probe

Write the Tate medium as a singleton matrix; a glance is its packed
probe output on an enlarged slot.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {J : Finset ℕ} {x y z : ℕ} {k : Set (Paint K)}

abbrev small (t : g.Medium MonoT) : g.Medium Unit :=
  fun x z a n _ _ => t x z a n ((),()) ((),())

abbrev cell := g.box Unit

abbrev plus (x z : ℕ) (a : Seam K) (k : Set (Paint K)) := insert (seam x z a) k

theorem into (x z : ℕ) (a : Seam K) (k) : {seam x z a} ⊆ plus x z a k :=
  singleton_subset_iff.mpr (mem_insert ..)

theorem addIn (x z : ℕ) (a : Seam K) (k) : k ⊆ plus x z a k := subset_insert ..

def pip (t : g.Medium MonoT) (x z : ℕ) (a : Seam K) (n : ℕ) :=
  (g.hatch (g.small t) x z a n).whisper hush

def glance (t : g.Medium MonoT) (x z : ℕ) (a : Seam K) (k) (d e : ℝ) :
    Cable (g.gate Unit x k) (Layer p g.cell g.S x (plus x z a k) d e) :=
  fun n => (dispatch ((g.hatch (g.small t) x z a n).cut (into ..)) _ _).comp (res _ (addIn ..) _)

omit [Fact p.Prime] in
theorem glance_chirp (t) (x z) (a) (k) (d e) :
    ∀ᶠ n in uf.f, Chirp (addIn ..) (g.glance t x z a k d e n)
      ((g.pip t x z a n).cut (into ..)) := by
  filter_upwards [slip_toll_eventually (K := K) g.S x d e] with n h
  unfold pip
  rw [← Ghost.whisper_cut]
  refine ⟨_,_,h,?_,rfl⟩
  unfold glance
  rw [dispatch_eq _ h]


variable {g T} {t : g.Medium MonoT}
  {w : Wire T (g.pier x k)} {d e : ℝ}

abbrev dot (w : Wire T (g.pier x k)) :=
  send T (emit g.F Unit k (g.base x) ()) w

omit [Fact p.Prime] in
theorem Faint.sealed (hw : g.Faint T t x z k w) (hd : 0 < d) (he : 0 < e) :
    send T (caulk p g.cell g.S x k d e) (dot w) = 0 := by
  apply read_ext T g.F Unit
  rintro ⟨⟩
  unfold caulk dot
  rw [map_zero, read_lift T _ _ _ _ _ (slip_eventually ..), read_emit, ite_eq_left rfl]
  exact (hw d e hd he).1


private theorem inl_cut {F : Fabric E.R (Paint K)} {k l} (i : k ⊆ l) (a) :
    ((F.pow Unit).res i a).comp (((F.powSpokes Unit).inl k ()).diag a)
      = (((F.powSpokes Unit).inl l ()).diag a).comp (F.res i a) := by
  unfold Spokes.inl Op.diag
  rw [← Op.cut_res, Op.cut_cut]

omit [Fact p.Prime] in
theorem Faint.glance_zero (hw : g.Faint T t x z k w) (hd : 0 < d) (he : 0 < e)
    {a} (ha : Postcard a) :
    send T (g.glance t x z a k d e) (dot w) = 0 := by
  apply read_ext T g.F Unit
  rintro ⟨⟩
  rw [map_zero, ← (hw d e hd he).2 a ha]
  unfold dot
  rw [← send_comp]
  apply send_chain
  filter_upwards [slip_toll_eventually (K := K) g.S x d e] with n h
  unfold cableComp emit readBus glance hatch car via
  rw [dispatch_eq _ h, dispatch_eq _ h, DC.Hom.comp_assoc, DC.Hom.comp_assoc, inl_cut,
    ← DC.Hom.comp_assoc, ← DC.Hom.comp_assoc,
    ← Op.putL_map, ← Op.putR_map, ← Spokes.entry_apply, Spokes.entry_cut, Spokes.entry_block]
  rfl

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
