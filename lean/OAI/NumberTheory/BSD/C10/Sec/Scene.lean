module
public import OAI.NumberTheory.BSD.C10.Sec.Actual
public import OAI.NumberTheory.BSD.Cat.Pt
public import OAI.NumberTheory.BSD.Cat.External.RightComm
import OAI.NumberTheory.BSD.C10.Sec.Carrier
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport Obj Function
open scoped External

namespace OAI.NumberTheory.BSD.C10

variable {b : EngineBase}

/-- An embedding and spanning samples of its codomain. -/
structure Scene (X : b.P.External) (α : Ind → Type 2) where
  ambient : Ind → b.C.Obj
  emb (i : Ind) : X.fin i ⟶ₒ ambient i
  inj (i : Ind) : Injective (emb i)
  sample (i : Ind) : α i → (ambient i).TPt
  span (i : Ind) : TPt.Spans (sample i)

namespace Scene
variable {X Y Z W : b.P.External} {α β γ δ : Ind → Type 2}

@[implicit_reducible]
def unit : Scene b.P.unit (fun _ => PUnit) where
  ambient _ := b.C.unit
  emb _ := b.C.unit.id
  inj _ := injective_id
  sample _ _ := TPt.unit
  span _ := TPt.Spans.unit.mono fun _ => ⟨.unit, rfl⟩

@[implicit_reducible]
def tens (s : Scene X α) (t : Scene Y β) :
    Scene (X ⊗ₓ Y) (fun i => α i × β i) where
  ambient i := s.ambient i ⊗ₒ t.ambient i
  emb i := s.emb i ⊗ₕ t.emb i
  inj i := Hom.tens_injective (s.inj i) (t.inj i)
  sample i p := s.sample i p.1 ⊗ᵖ t.sample i p.2
  span i := (s.span i).tens (t.span i)

/-- The arrow tracks the specified sample manipulation. -/
def Tracks (s : Scene X α) (t : Scene Y β) (f : X ⟶ₓ Y) (m : ∀ i, α i → β i) : Prop :=
  ∀ i, ∃ F, Sq (s.emb i) (t.emb i) (f.fin i) F ∧
    ∀ a, F.pt (s.sample i a) = t.sample i (m i a)

namespace Tracks
variable {s : Scene X α} {t : Scene Y β} {u : Scene Z γ} {v : Scene W δ}
variable {f : X ⟶ₓ Y} {m : ∀ i, α i → β i}

/-- Arrow uniqueness. -/
theorem eq {g : X ⟶ₓ Y} {n : ∀ i, α i → β i}
    (hf : s.Tracks t f m) (hg : s.Tracks t g n)
    (h : ∀ i a, m i a = n i a) : f = g := by
  refine External.Hom.ext fun i => (Hom.cancel_left (t.inj i)).mp ?_
  obtain ⟨F,qF,rF⟩ := hf i
  obtain ⟨G,qG,rG⟩ := hg i
  have e : F = G := TPt.test (s.span i) fun _ => by rw [rF, rG, h]
  rw [qF.w, qG.w, e]

theorem trans {g : Y ⟶ₓ Z} {n : ∀ i, β i → γ i}
    (hf : s.Tracks t f m) (hg : t.Tracks u g n) :
    s.Tracks u (g ∘ₓ f) (fun i a => n i (m i a)) := by
  intro i
  obtain ⟨F,qF,rF⟩ := hf i
  obtain ⟨G,qG,rG⟩ := hg i
  exact ⟨_, qF.horiz qG, fun _ => by rw [Hom.comp_pt, rF, rG]⟩

theorem tens {g : Z ⟶ₓ W} {n : ∀ i, γ i → δ i}
    (hf : s.Tracks t f m) (hg : u.Tracks v g n) :
    (s.tens u).Tracks (t.tens v) (f ⊗ₕₓ g) (fun i a => (m i a.1, n i a.2)) := by
  intro i
  obtain ⟨F,qF,rF⟩ := hf i
  obtain ⟨G,qG,rG⟩ := hg i
  exact ⟨_, qF.tens qG, fun _ =>
    (Hom.tens_pt F G _ _).trans (congrArg₂ _ (rF _) (rG _))⟩

variable (s t u)

theorem id : s.Tracks s X.id (fun _ a => a) :=
  fun _ => ⟨_, Sq.hid _, fun _ => id_pt _⟩

theorem braid :
    (s.tens t).Tracks (t.tens s) (External.braid X Y).hom (fun _ a => (a.2, a.1)) :=
  fun _ => ⟨_, (braid_sq _ _).flip, fun _ => braid_pt _ _⟩

theorem assoc :
    ((s.tens t).tens u).Tracks (s.tens (t.tens u)) (External.assoc X Y Z).hom
      (fun _ a => (a.1.1, a.1.2, a.2)) :=
  fun _ => ⟨_, (assoc_sq _ _ _).flip, fun _ => assoc_pt _ _ _⟩

theorem unitLeft_symm :
    s.Tracks (unit.tens s) (External.unitLeft X).symm.hom (fun _ a => (⟨⟩, a)) :=
  fun _ => ⟨_, (unitLeft_sq _).flip.hinv, fun _ => unitLeft_symm_pt _⟩

theorem unitRight_symm :
    s.Tracks (s.tens unit) (External.unitRight X).symm.hom (fun _ a => (a, ⟨⟩)) :=
  fun _ => ⟨_, (unitRight_sq _).flip.hinv, fun _ => unitRight_symm_pt _⟩

theorem unitRight :
    (s.tens unit).Tracks s (External.unitRight X).hom (fun _ a => a.1) :=
  fun _ => ⟨_, (unitRight_sq _).flip, fun _ => unitRight_pt _⟩

private theorem rightComm_pt {C : Stage} [C.Tensor] {A B D : C.Obj}
    (x : A.TPt) (y : B.TPt) (z : D.TPt) :
    (rightComm A B D).hom.pt ((x ⊗ᵖ y) ⊗ᵖ z) = (x ⊗ᵖ z) ⊗ᵖ y := by
  rw [rightComm_hom, Hom.comp_pt, Hom.comp_pt, assoc_pt, Hom.tens_pt,
    id_pt, braid_pt, assoc_symm_pt]

theorem rightComm :
    ((s.tens t).tens u).Tracks ((s.tens u).tens t) (External.rightComm X Y Z).hom
      (fun _ a => ((a.1.1, a.2), a.1.2)) :=
  fun _ => ⟨_, (rightComm_sq _ _ _).flip, fun _ => rightComm_pt _ _ _⟩

end Tracks
end Scene
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C09.Player
open C10

variable {G : PhaseGroup} {D : Deck G} (p : Player D)
variable {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
variable {w : ι → ℝ} {u : κ → ℝ} {v : τ → ℝ}

/-- Label for a vertex (specifies a probe point of its factor). -/
abbrev Label : Type 2 := ∀ t : ℝ, (p.tapeObj t).TPt

def sample (w : ι → ℝ) (a : ι → p.Label) : (p.cabin w).TPt :=
  TPt.tensor fun j => a j (w j)

private theorem spans_eval {C : Stage} [C.Tensor] (X : ℝ → C.Obj) (t : ℝ) :
    TPt.Spans (fun a : ∀ u, (X u).TPt => a t) :=
  TPt.Spans.all.mono fun x => by
    obtain ⟨a,h⟩ := Function.surjective_eval (β := fun u => (X u).TPt) t x
    exact ⟨a, h.symm⟩

theorem spans_sample (w : ι → ℝ) : TPt.Spans (p.sample w) :=
  TPt.Spans.tensor (x := fun j (a : p.Label) => a (w j)) (fun j => spans_eval p.tapeObj (w j))

theorem reorder_sample (e : κ ≃ ι) (h : ∀ j, w (e j) = u j) (a : ι → p.Label) :
    (p.reorder e h).hom.pt (p.sample w a) =
      p.sample u (fun j => a (e j)) := by
  obtain rfl : (fun j => w (e j)) = u := funext h
  rw [p.reorder_def]
  exact tensorEquiv_symm_pt ..

theorem reorder_symm_sample (e : κ ≃ ι) (h : ∀ j, w (e j) = u j) (a : κ → p.Label) :
    (p.reorder e h).symm.hom.pt (p.sample u a) =
      p.sample w (fun j => a (e.symm j)) := by
  apply Iso.symm_pt_of
  simp only [reorder_sample, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
theorem splice_sample
    {f : κ ↪ ι} {g : τ ↪ ι} (b : Partition f g)
    (h : ∀ j, w (f j) = u j) (k : ∀ j, w (g j) = v j)
    (a : ι → p.Label) :
    (p.splice b h k).hom.pt (p.sample w a) =
      p.sample u (fun j => a (f j)) ⊗ᵖ p.sample v (fun j => a (g j)) := by
  rw [splice, Iso.trans_pt, reorder_sample]
  exact tensorSum_pt ..

end OAI.NumberTheory.BSD.C09.Player

namespace OAI.NumberTheory.BSD.C10

namespace Config.Iso
variable {c d : Cfg} {n : ℕ}

def back (f : c.Iso d) (x : d.NodeAll n) : c.NodeAll n :=
  (Equiv.ofBijective f.nodeAll ⟨f.nodeAll.injective, f.nodeAll_surj n⟩).symm x

theorem nodeAll_back (f : c.Iso d) (x : d.NodeAll n) :
    f.nodeAll (f.back x) = x :=
  (Equiv.ofBijective f.nodeAll ⟨f.nodeAll.injective, f.nodeAll_surj n⟩).apply_symm_apply x

theorem back_nodeAll (f : c.Iso d) (x : c.NodeAll n) :
    f.back (f.nodeAll x) = x :=
  f.nodeAll.injective (f.nodeAll_back _)

end Config.Iso

namespace Actual
variable {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Genuine]
variable {c d z : Cfg} {p : Pack palette}

@[implicit_reducible]
def secScene (c : Cfg) :
    Scene (A.engine.sec c) (fun i => c.NodeAll (spanN i) → A.player.Label) where
  ambient i := A.player.secCabin c i
  emb i := A.embed c i
  inj i := A.embed_injective c i
  sample _ := A.player.sample _
  span _ := A.player.spans_sample _

@[implicit_reducible]
def outScene (x : Exit p) :
    Scene (A.engine.out x) (fun i => p.Node (spanN i) → A.player.Label) where
  ambient i := (A.engine.out x).fin i
  emb i := ((A.engine.out x).fin i).id
  inj _ := injective_id
  sample i a := (A.take x i).pt (A.player.sample _ a)
  span i := (A.player.spans_sample _).epi (A.take_surjective x i)

theorem tracks_rename (f : c.Iso d) :
    (A.secScene c).Tracks (A.secScene d) (A.engine.rename f).hom
      (fun _ a j => a (f.back j)) :=
  fun i => ⟨_, ⟨A.embed_rename f i⟩, fun _ => A.player.reorder_symm_sample ..⟩

theorem tracks_rename_symm (f : c.Iso d) :
    (A.secScene d).Tracks (A.secScene c) (A.engine.rename f).symm.hom
      (fun _ a j => a (f.nodeAll j)) :=
  fun i =>
    have h : Sq (A.embed c i) (A.embed d i)
        ((A.engine.rename f).fin i).hom (A.player.relabel f i).hom := ⟨A.embed_rename f i⟩
    ⟨_, h.hinv, fun _ => by rw [C09.Player.relabel, Iso.symm_symm]; exact A.player.reorder_sample ..⟩

theorem tracks_split (f : Block c d z) :
    (A.secScene d).Tracks ((A.secScene c).tens (A.secScene z)) (A.engine.split f).hom
      (fun _ a => (fun j => a (f.nodeAll j), fun j => a (f.rest.nodeAll j))) :=
  fun i => ⟨_, ⟨A.embed_split f i⟩, fun _ => A.player.splice_sample ..⟩

theorem tracks_nil :
    (A.secScene _).Tracks .unit A.engine.nil.hom (fun _ _ => ⟨⟩) :=
  fun i =>
    letI := C09.Player.empty_blank (spanN i)
    ⟨_, ⟨A.embed_nil i⟩, fun a =>
      let w := Config.widthAll (.blank palette .empty) A.player.N.a i
      tensorEmpty_pt (fun j => A.player.tapeObj (w j)) (fun j => a j (w j))⟩

theorem tracks_exit (f : Face c d p) (x : Exit p) :
    (A.secScene d).Tracks ((A.secScene c).tens (A.outScene x)) (A.engine.exit f x)
      (fun _ a => (fun j => a (f.nodeAll j), fun j => a (f.detached j))) := by
  intro i
  refine ⟨(A.player.secCabin c i).id ⊗ₕ A.take x i ∘ₒ (A.player.face f i).hom,
    ⟨A.embed_exit f x i⟩, fun a => ?_⟩
  change Hom.pt _ (A.player.sample _ a) = _
  rw [Hom.comp_pt, C09.Player.face, A.player.splice_sample, Hom.tens_pt, id_pt]
  rfl

theorem tracks_π {x y : Exit p} (h : x ≤ y) :
    (A.outScene y).Tracks (A.outScene x) (A.engine.π h) (fun _ a => a) := by
  intro i
  refine ⟨_, Sq.vid _, fun a => ?_⟩
  change Hom.pt _ ((A.take y i).pt (A.player.sample _ a)) = _
  rw [← Hom.comp_pt, A.π_take h i]
  rfl

end Actual
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.Actual

/-! ### Isomorphisms of outputs

General principle: an isomorphism of carriers taking the curtains
to the appropriate kernel induces an isomorphism, tracking labels
as directed.
-/

variable {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Genuine]
variable {p q r : Pack palette}

private theorem tracks_out_via
    {x : Exit p} {Y : A.engine.P.External} {β : Ind → Type 2} {t : Scene Y β}
    {m : ∀ i, (p.Node (spanN i) → A.player.Label) → β i}
    {W : Ind → D.A.N.Obj}
    (e : ∀ i, A.player.outCabin p i ≅ₒ W i)
    (k : ∀ i, W i ⟶ₒ Y.fin i) (hk : ∀ i, Surjective (k i))
    (hker : ∀ i, (D.A.nG.mapIso (e i)).cut (A.player.curtains _ (x.portion A.player.N.a)) =
      (D.A.nG.map (k i)).ker)
    (hpt : ∀ i a, (t.emb i).pt ((k i).pt ((e i).hom.pt (A.player.sample _ a))) =
      t.sample i (m i a)) :
    ∃ u, (A.outScene x).Tracks t (External.Iso.hom u) m := by
  have h (i : Ind) :
      ∃ u : (A.engine.out x).fin i ≅ₒ Y.fin i,
        u.hom ∘ₒ A.take x i = k i ∘ₒ (e i).hom := by
    refine Factor.epiIso (A.take_surjective x i) ((hk i).comp (e i).surjective)
      (D.A.nG.injective_cut ?_)
    rw [AddFun.cut_ker, AddFun.cut_ker, A.ker_take, AddFun.map_comp,
      Hom.ker_comp, ← hker]
    change _ = (D.A.nG.mapIso (e i)).hom.comap _
    rw [Iso.comap_eq_cut, Iso.symm_cut_cut]
  choose u hu using h
  refine ⟨.ofFin u, fun i => ⟨t.emb i ∘ₒ (u i).hom, ⟨rfl⟩, fun a => ?_⟩⟩
  change Hom.pt _ ((A.take x i).pt (A.player.sample _ a)) = _
  rw [Hom.comp_pt, ← Hom.comp_pt (u i).hom, hu, Hom.comp_pt, hpt]

theorem tracks_out_reorder {x : Exit p} {y : Exit q}
    (e : ∀ i : Ind, q.Node (spanN i) ≃ p.Node (spanN i))
    (hw : ∀ i j, p.width A.player.N.a i (e i j) = q.width A.player.N.a i j)
    (hp : ∀ i j, x.portion A.player.N.a (e i j) = y.portion A.player.N.a j) :
    ∃ u : A.engine.out x ≅ₓ A.engine.out y,
      (A.outScene x).Tracks (A.outScene y) u.hom (fun i a j => a (e i j)) := by
  refine A.tracks_out_via (fun i => A.player.reorder (e i) (hw i)) (A.take y)
    (A.take_surjective y) (fun i => ?_) (fun i a => ?_)
  · rw [A.player.reorder_curtains, A.ker_take]
    exact congrArg _ (funext (hp i))
  · rw [A.player.reorder_sample]
    exact id_pt _

theorem tracks_out_unit [IsEmpty p.aux.ix] [IsEmpty p.ord.ix] (x : Exit p) :
    ∃ u : A.engine.out x ≅ₓ A.engine.P.unit,
      (A.outScene x).Tracks .unit u.hom (fun _ _ => ⟨⟩) := by
  have (n : ℕ) : IsEmpty (p.Node n) :=
    ⟨Sum.rec (fun v => isEmptyElim v.1) (fun v => isEmptyElim v.1)⟩
  refine A.tracks_out_via (fun _ => tensorEmpty _) (fun _ => D.A.N.unit.id)
    (fun _ => surjective_id) (fun i => ?_) (fun i a => ?_)
  · rw [C09.Player.curtains, iSup_of_empty, map_bot, AddFun.map_id, Hom.ker_id]
  · rw [C09.Player.sample, tensorEmpty_pt, id_pt]
    exact id_pt _

theorem tracks_out_split {f : p.Hom r} {g : q.Hom r}
    (s : Pack.Partitioned f g) {x : Exit p} {y : Exit q} {z : Exit r}
    (hx : z.res f = x) (hy : z.res g = y) :
    ∃ u : A.engine.out z ≅ₓ A.engine.out x ⊗ₓ A.engine.out y,
      (A.outScene z).Tracks ((A.outScene x).tens (A.outScene y)) u.hom
        (fun _ a => (fun j => a (f.node j), fun j => a (g.node j))) := by
  refine A.tracks_out_via
    (fun i => A.player.splice (s.node _) (f.width_node _ i) (g.width_node _ i))
    (fun i => A.take x i ⊗ₕ A.take y i)
    (fun i => Hom.tens_surjective (A.take_surjective x i) (A.take_surjective y i))
    (fun i => ?_) (fun i a => ?_)
  · rw [A.player.splice_curtains, D.A.nG_map_tens, Hom.ker_tens,
      A.ker_take, A.ker_take, ← hx, ← hy]
    exact congrArg₂ _ (congrArg _ (funext (z.portion_node _ f)))
      (congrArg _ (funext (z.portion_node _ g)))
  · rw [A.player.splice_sample, Hom.tens_pt]
    change (Obj.id _ ⊗ₕ Obj.id _).pt _ = _
    rw [id_tens_id, id_pt]
    rfl

/-! ### Smallness of the family of outputs up to isomorphism -/

theorem out_small :
    ∃ (I : Type) (X : I → A.engine.P.External),
      ∀ (p : Pack palette) (x : Exit p), ∃ i, Nonempty (A.engine.out x ≅ₓ X i) := by
  let a := A.player.N.a
  let Code := Ind → Σ n, Fin n → ℝ × Portion
  let Fits (c : Code) (p : Pack palette) (x : Exit p) :=
    ∃ e : ∀ i, p.Node (spanN i) ≃ Fin (c i).1,
      ∀ i j, (c i).2 (e i j) = (p.width a i j, x.portion a j)
  let I := {c // ∃ p x, Fits c p x}
  choose q y hy using fun d : I => d.2
  refine ⟨I, fun d => A.engine.out (y d), fun p x => ?_⟩
  let f (i : Ind) := Finite.equivFin (p.Node (spanN i))
  let c : Code := fun i => ⟨_, fun j =>
    (p.width a i ((f i).symm j), x.portion a ((f i).symm j))⟩
  have h : Fits c p x := ⟨f, fun i j => by simp only [c, Equiv.symm_apply_apply]⟩
  let d : I := ⟨c,p,x,h⟩
  obtain ⟨g,hg⟩ := hy d
  have u := A.tracks_out_reorder (x := x) (y := y d) (fun i => (g i).trans (f i).symm)
    (fun i j => congrArg Prod.fst (hg i j))
    (fun i j => congrArg Prod.snd (hg i j))
  exact ⟨d, ⟨u.choose⟩⟩

end OAI.NumberTheory.BSD.C10.Actual
