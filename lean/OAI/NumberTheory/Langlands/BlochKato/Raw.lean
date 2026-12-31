module

public import OAI.NumberTheory.Langlands.BlochKato.MFrame.Frame
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.MarkerLaws

/-!
# Raw ports for registers

Choose an exact marker frame, identify labels, compare register to
wire realization of the frame, include into a covering word.
Independent of choices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet BlochKato
open scoped Pointwise

variable {R : Arith} {W : Wires R} {r : Regs finiteKit.groupoid R}
  {A B C D : Lab finiteKit} {p : Place A} {q : Place B}
  {X Y : Ctx Tag} {U V : Word}

namespace BlochKato

open MFrame

theorem exists_gate_eq_wires (p : Place A) (q : Place B) (h : p.wires = q.wires) :
    ∃ f : A.Gate B, ∀ x, f (p x) = q x := by
  obtain ⟨f,rfl⟩ := p.exists_relabel q h
  exact ⟨f, fun _ => rfl⟩

theorem exists_scan (p : Place A) (e : U.Placement) (h : p.wires ⊆ e.range) :
    ∃ (X : Ctx Tag) (u : MFrame X) (f : A.Gate (label X)) (j : Ctx.Emb X U.toCtx),
      u.wires = p.wires ∧ (∀ x, f (p x) = u.read x) ∧ (∀ i, e.wire (j i) = u.wire i) := by
  obtain ⟨X,u,hu⟩ := exists_exact p.finite p.marker
  obtain ⟨f,hf⟩ := exists_gate_eq_wires p u.place hu.symm
  have : ∀ i, ∃ k, e.wire k = u.wire i := fun i => h (hu.le ⟨i,rfl⟩)
  choose g hg using this
  exact ⟨X,u,f,⟨g, fun i i' a => u.injective ((hg i).symm.trans (by rw [a, hg]; rfl)),
    fun i => (e.tag _).symm.trans (congrArg Wire.tag (hg i))⟩, hu, hf, hg⟩

namespace Mooring

variable (m : Mooring r W)

open Port

private theorem unique (p : Place A) (e : U.Placement) (h : p.wires ⊆ e.range) :
    ∃ P : BPort (r.bundle A) (W.obj U), ∀ {Y : Ctx Tag} (v : MFrame Y)
      (g : A.Gate (label Y)) (k : Ctx.Emb Y U.toCtx),
      v.wires = p.wires → (∀ x, g (p x) = v.read x) → (∀ i, e.wire (k i) = v.wire i) →
      P = (ofIso ((r.bGate g).trans (v.compare m))).trans (k.port W.label) := by
  obtain ⟨X,u,f,j,hu,hf,hj⟩ := exists_scan p e h
  refine ⟨(ofIso ((r.bGate f).trans (u.compare m))).trans (j.port W.label),
    fun {Y} v g k hv hg hk => ?_⟩
  obtain ⟨t,ht⟩ := u.exists_iso v (hu.trans hv.symm)
  have gg : f.trans (coherence t) = g := Lab.Gate.ext (by
    intro a; obtain ⟨x,rfl⟩ := p.surj a
    rw [Lab.Gate.trans_apply, hf, hg]
    exact coherence_read ht x)
  have jj : j = t.emb.trans k := Ctx.Emb.ext fun i =>
    e.injective ((hj i).trans ((hk (t i)).trans (ht i)).symm)
  erw [jj, Ctx.Emb.port_trans, t.port_emb, ← trans_assoc, ← ofIso_trans,
    ← gg, r.bGate_trans]
  rw [IsoA.trans_assoc, IsoA.trans_assoc, compare_coherence m u]
  rfl

def raw (p : Place A) (e : U.Placement) (h : p.wires ⊆ e.range) :
    BPort (r.bundle A) (W.obj U) :=
  (unique m p e h).choose

theorem raw_eq (p : Place A) (e : U.Placement) (h)
    (u : MFrame X) (f : A.Gate (label X)) (j : Ctx.Emb X U.toCtx)
    (hu : u.wires = p.wires) (hf : ∀ x, f (p x) = u.read x)
    (hj : ∀ i, e.wire (j i) = u.wire i) :
    m.raw p e h = (ofIso ((r.bGate f).trans (u.compare m))).trans (j.port W.label) :=
  (unique m p e h).choose_spec u f j hu hf hj

@[expose] def rawMarker : RawMarker r W where
  raw {_} p {_} e h := m.raw p e h
  raw_pull {_} p {_ _} k e h := by
    obtain ⟨X,u,f,j,hu,hf,hj⟩ := exists_scan p (e.pull k) h
    rw [m.raw_eq _ _ _ u f j hu hf hj, m.raw_eq p e _ u f (j.trans k) hu hf hj,
      Ctx.Emb.port_trans]
    exact trans_assoc (ofIso ((r.bGate f).trans (u.compare m))) (j.port W.label) (W.port k)
  raw_relabel {_ _} p t {_} e h := by
    obtain ⟨X,u,f,j,hu,hf,hj⟩ := exists_scan (p.relabel t) e h
    erw [m.raw_eq _ _ _ u f j hu hf hj, m.raw_eq p _ _ u (t.trans f) j hu hf hj,
      r.bGate_trans, IsoA.trans_assoc, ofIso_trans (r.bGate t)]
    exact (trans_assoc (ofIso (r.bGate t)) (ofIso ((r.bGate f).trans (u.compare m))) (j.port W.label)).symm
  raw_sym {_} g p q hw hr {_} e hp hq := by
    obtain ⟨X,u,f,j,hu,hf,hj⟩ := exists_scan p e hp
    have hv : (g • u).wires = q.wires := by rw [wires_smul, hw, hu]
    have hg : ∀ x, f (q x) = (g • u).read x := by
      intro x
      obtain ⟨x,rfl⟩ := MulAction.surjective g x
      rw [hr, hf, read_smul]
    rw [m.raw_eq q (g • e) _ (g • u) f j hv hg (fun i => by simp [hj]), m.raw_eq _ _ _ u f j hu hf hj,
      compare_same m (g • u) u]
  raw_times {A B} p q d {U V} e e' de he he' := by
    obtain ⟨X,u,f,j,hu,hf,hj⟩ := exists_scan p e he
    obtain ⟨Y,v,g,k,hv,hg,hk⟩ := exists_scan q e' he'
    have D : Disjoint u.wires v.wires := by rwa [hu, hv]
    have w : (u.pair v D).wires = (p.times q d).wires := by simp [hu, hv]
    have r₁ : ∀ x, (f.prod g) ((p.times q d) x) = (u.pair v D).read x :=
      fun x => congrArg₂ Prod.mk (hf x) (hg x)
    have t : ∀ i, (e.pair e' de).wire (j.pair k i) = (u.pair v D).wire i := by
      rintro (i|i); exact hj i; exact hk i
    have s :
        (r.bMul A B).trans ((r.bGate (f.prod g)).trans ((u.pair v D).compare m)) =
          ((r.bGate f).trans (u.compare m)).tensor ((r.bGate g).trans (v.compare m)) := by
      erw [← IsoA.trans_assoc, r.bGate_prod, IsoA.trans_assoc, compare_pair]
      exact (IsoA.tensor_trans ..).symm
    rw [m.raw_eq (p.times q d) (e.pair e' de) _ _ _ _ w r₁ t,
      m.raw_eq p e he u f j hu hf hj, m.raw_eq q e' he' v g k hv hg hk]
    erw [← trans_assoc, ← ofIso_trans, s]
    erw [ofIso_tensor, Ctx.Emb.port_pair]
    exact tensor_trans_tensor _ _ _ _

end Mooring

namespace MFrame

@[expose] def placement (u : MFrame U.toCtx) : U.Placement :=
  ⟨u.wire, u.injective, fun _ => rfl⟩

theorem range_placement (u : MFrame U.toCtx) : u.placement.range = u.wires := rfl

theorem raw_placement (m : Mooring r W) (u : MFrame U.toCtx) :
    m.raw u.place u.placement (show u.wires ⊆ u.wires from .rfl) =
      .ofIso (u.compare m) := by
  erw [m.raw_eq _ _ _ u (.refl _) (.refl _) rfl (fun _ => rfl) (fun _ => rfl),
    r.bGate_refl, Ctx.Emb.port_refl, IsoA.refl_trans]
  exact Port.trans_refl _

end MFrame

/-! ## Finite renaming

Choose a frame exactly on the affected wires (promoting to nonempty
range). Self-isomorphism implementing the permutation. `raw`
converts insertion of its label coherence to bundle coherence;
then `Mega.Valid.lifts_finite`.
-/

namespace MFrame

theorem exists_word {s : Set Wire} (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag) :
    ∃ (U : Word) (u : MFrame U.toCtx), s ⊆ u.wires := by
  let w : Wire := ⟨Mark.tag 0, Classical.ofNonempty⟩
  obtain ⟨X,u,hu⟩ := exists_exact (hs.insert w) (by
    rintro _ (rfl|h); exact ⟨0,rfl⟩; exact hm _ h)
  obtain ⟨i,-⟩ := hu.ge (Set.mem_insert w s)
  exact ⟨⟨X,⟨i⟩⟩,u, Set.subset_insert w s |>.trans hu.ge⟩

private theorem exists_rename (u : MFrame X) (g : Sym)
    (hg : ∀ w ∉ u.wires, g • w = w) :
    ∃ t : Ctx.Iso X X,
      (∀ i, u.wire (t i) = g • u.wire i) ∧
      (∀ x : Config, u.place.gate (coherence t).toEquiv x = g • x) := by
  have inv (w) (h : w ∉ u.wires) : g⁻¹ • w = w := by
    rw [inv_smul_eq_iff, hg w h]
  have : (g • u).wires = u.wires := by
    rw [wires_smul]
    apply Set.Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      by_contra h; exact h (by rw [← inv _ h, inv_smul_smul]; exact hw)
    · intro w hw
      refine ⟨_, ?_, smul_inv_smul g w⟩
      by_contra h; exact h (by rw [← hg _ h, smul_inv_smul]; exact hw)
  obtain ⟨t,ht⟩ := exists_iso _ _ this
  refine ⟨t, ht, fun x => Agree.eq (u.place.eq_iff.mp ?_) ((u.place.moves_gate _).off x |>.trans ?_)⟩
  · rw [Place.read_gate]
    have := coherence_read ht (g • x)
    rw [read_smul] at this
    exact this
  · rintro ⟨a,b⟩ h
    rw [smul_config_apply]
    exact congrArg (fun c => show Alpha a from x ⟨a,c⟩) (congrArg Wire.copy (inv _ h)).symm

theorem insert_coherence (m : Mooring r W) (u : MFrame U.toCtx)
    (t : Ctx.Iso U.toCtx U.toCtx) :
    (m.raw u.place u.placement (.refl u.wires)).insertIso (r.bGate (coherence t)) =
      t.coh W.label := by
  erw [raw_placement, Port.insertIso_ofIso, compare_coherence m u u t,
    ← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans]

end MFrame

open scoped Ac in
private theorem mk_insertIso {C : Ac} [Tensor C] {X Y : C} (Z : C)
    (e : IsoA (X ⊗ₒ Z) Y) (f : IsoA X X) :
    (Port.mk Z e).insertIso f = e.symm.trans ((f.tensor (.refl Z)).trans e) :=
  IsoA.ext (Port.insert_mk Z e f.hom)

theorem Mooring.gate_rename {M : Mega W} (m : Mooring r W) (k : MarkerGate r M)
    (hk : k.toRawMarker = m.rawMarker)
    (s : Set Wire) (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w ∉ s, g • w = w)
    (c : Circuit) (h : ∀ x : Config, g • x = c x) :
    M.Lifts g (k.gate c) := by
  obtain ⟨U,u,hu⟩ := MFrame.exists_word hs hm
  have off : ∀ w ∉ u.wires, g • w = w := fun w hw => hg w (mt (@hu w) hw)
  obtain ⟨t,ht,ht'⟩ := u.exists_rename g off
  have : u.place.gate (coherence t).toEquiv = c := Circuit.ext fun x => (ht' x).trans (h x)
  have hi :
      (k.raw u.place u.placement (.refl u.wires)).insertIso (r.bGate (coherence t)) =
        t.coh W.label := by rw [hk]; exact insert_coherence m u t
  obtain ⟨P,e,he⟩ := (M.land u.placement).exists_mk
  rw [← this, k.gate_place, ← k.land_raw _ u.placement (.refl u.wires),
    Port.insertIso_trans, Port.insertIso_map, hi, he, mk_insertIso]
  exact k.valid.lifts_finite u.placement t g (Word.Placement.ext fun i => (ht i).symm) off he

end BlochKato
end OAI.NumberTheory.Langlands
