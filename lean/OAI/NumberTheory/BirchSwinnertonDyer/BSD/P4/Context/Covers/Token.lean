module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

/-! ## Token -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

/-- A represented twist with dialect (word + cuts) compatible
across placements. We only retain concentrated tokens. -/
structure Token (h : C.Covers G s) {I : Type} (u : I → ℝ)
    (w : I × Cab k → Wrd ↥s) (ps : List (Cut (h.wx u).T)) (n : NT u s) : Prop where
  valid : (h.wx u).Valid w
  still : Still w
  cuts : h.CutsOK ps
  forest : (h.wx u).Forest false ps
  conc : Concentrated ((h.wx u).station.slot w ps) (h.tm u n)

namespace Token

variable {w ps n} (x : h.Token u w ps n)

include x in
lemma blank : (⟨w,ps⟩ : (h.wx u).Tray).Blank :=
  ((h.wx u).loose_ord _).blankG x.valid x.forest

include x in
lemma exists_obj :
    ∃ v, Nonempty (RepAt ((h.wx u).station.slot w ps) (h.tm u n) v) := by
  let b : (h.wx u).Box := ⟨⟨w,ps⟩,h.tm u n⟩
  obtain ⟨v,⟨e⟩⟩ := (show b.Sound from ⟨x.blank, x.conc⟩).repr
  exact ⟨v,⟨⟨e.symm⟩⟩⟩

noncomputable def obj : (h.wx u).vpG (.clear _) := x.exists_obj.choose

noncomputable def rep : RepAt ((h.wx u).station.slot w ps) (h.tm u n) x.obj :=
  x.exists_obj.choose_spec.some

lemma model {w} (hv : (h.wx u).Valid w) (hs : Still w)
    (hc : Concentrated ((h.wx u).station.X w) (h.tm u n)) :
    h.Token u w [] n :=
  ⟨hv,hs,h.cutsOK_nil,Forest.nil,hc⟩

@[expose] def inc {m} (y : h.Token u w ps m) (l : n ≤ m) : x.obj ⟶ y.obj :=
  x.rep.send y.rep ((Γ ((h.wx u).station.slot w ps)).map
    (homOfLE ((h.tm u).monotone l)))

@[expose] def proj (x : h.Token u w [] n) (y : h.Token u w ps n) : x.obj ⟶ y.obj :=
  x.rep.send y.rep ((Γmap (QSlot.π ((h.wx u).station.X w) ps)).app _)

lemma pull (x : h.Token u w [] n)
    (r : J → I) (hr : Lin v (u ∘ r)) :
    h.Token v (w ∘ row r) [] (reindexNT s r hr n) :=
  model (h.step_word r hr w ▸ (h.step r hr).valid x.valid) (x.still.pull r)
    (h.step_tm r hr n ▸
     ((h.step r hr).txnToG (.clear _) x.valid (h.step_word r hr w)).conc x.conc)

@[expose] def cmp (x : h.Token u w [] n)
    (r : J → I) (hr : Lin v (u ∘ r)) :
    ((h.step r hr).pullG (.clear _)).obj x.obj ≅ (x.pull r hr).obj :=
  ((h.step r hr).txnToG (.clear _) x.valid (h.step_word r hr w)).repIsoTo
    (h.step_tm r hr n) x.rep (x.pull r hr).rep

end Token

structure Portable {w z' : I × Cab k → Wrd ↥s} (ps : List (Cut (h.wx u).T)) (k' : Gate (h.wx u).b ↥s)
    (f : ∀ i : I × Cab k, WOp (w i) (z' i)) : Prop where
  cuts : ps = k'.cuts (h.wx u).dial
  works : (h.wx u).station.Works k' 0 f
  fixed : FixedMat f
  enlarge {z : Finset ℝ} (hz : C.Covers G z) (st : s ⊆ z) :
    (hz.wx u).station.Works (k'.reaxis (Set.inclusion st)) 0
      (fun i => (f i).reaxis (Set.inclusion st))

@[expose] def Token.arrow {w z' ps n} (x : h.Token u w ps n) (y : h.Token u z' ps n)
    (f : ∀ i, WOp (w i) (z' i)) : x.obj ⟶ y.obj :=
  x.rep.send y.rep ((Γmap ((h.wx u).station.eval _ 0 f).nat).app _)

/-- Arrows used in reduction. -/
inductive Arc : ∀ {w ps n w' qs m} (x : h.Token u w ps n) (y : h.Token u w' qs m),
    (x.obj ⟶ y.obj) → Prop
  | inc {w ps n m} (x : h.Token u w ps n) (y : h.Token u w ps m) (l : n ≤ m) :
      Arc x y (x.inc y l)
  | proj {w ps n} (x : h.Token u w [] n) (y : h.Token u w ps n) :
      Arc x y (x.proj y)
  | arrow {w w' ps n} (x : h.Token u w ps n) (y : h.Token u w' ps n)
      {k' f} (pf : Portable ps k' f) : Arc x y (x.arrow y f)

abbrev Token.pullOnly {w n} (x : h.Token u w [] n) (r : J → I) :=
  x.pull r (Lin.refl (u ∘ r))

abbrev Token.sig {w n} (x : h.Token u w [] n) (β : I → Type) :=
  x.pullOnly (Sigma.fst (β := β))

@[expose] def Token.total {w n} (x : h.Token u w [] n) (β : I → Type) [∀ i, Fintype (β i)]
    (f : (x.sig β).obj ⟶ (x.sig β).obj)
    (i : I) (d : Cab k) : x.obj.raw (i,d) ⟶ x.obj.raw (i,d) :=
  let m := x.cmp (Sigma.fst (β := β)) (.refl _)
  ∑ j : β i, (m.hom ≫ f ≫ m.inv).raw (⟨i,j⟩,d)

/-- Rigidity test. Keep track of vanishing on images of endomorphisms. -/
structure Memo (h : C.Covers G s) where
  seen {I : Type} {u : I → ℝ} {w ps n} (x : h.Token u w ps n) :
    AddSubmonoid (x.obj ⟶ x.obj)
  forward {I : Type} {u : I → ℝ} {w ps n w' qs m} {x : h.Token u w ps n} {y : h.Token u w' qs m}
    {f} : Arc x y f → (𝟙 _ ∈ seen x) → ∀ g, (g ≫ f) ∈ seen y
  back {I : Type} {u : I → ℝ} {w ps n w' qs m} {x : h.Token u w ps n} {y : h.Token u w' qs m}
    {f} : Arc x y f → IsSplitMono f → (𝟙 _ ∈ seen y) → (𝟙 _ ∈ seen x)
  batch {I : Type} {u : I → ℝ} {w n} (x : h.Token u w [] n)
    (β : I → Type) [∀ i, Fintype (β i)]
    (hb : ExpLin u (fun i => Fintype.card (β i))) {g}
    (hg : g ∈ seen (x.sig β))
    {f : x.obj ⟶ x.obj} (ht : ∀ i d, f.raw (i,d) = x.total β g i d) :
    f ∈ seen x

namespace Memo

variable (M : Memo h)

@[expose] def Done {w ps n} (x : h.Token u w ps n) : Prop :=
  𝟙 _ ∈ M.seen x

@[expose] def Hit (u : I → ℝ) (w ps n) :=
  ∀ x : h.Token u w ps n, M.Done x

@[expose] def Seed : Prop :=
  ∀ {I : Type} (u : I → ℝ), M.Hit u (fun _ => 1) [] (reference C.R u s)

end Memo

end BSD.P4.Context.Covers
end

/-! ## Lemmas -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Memo

variable (M : Memo h) {w w' ps n m}

lemma done_of_epi {qs} {x : h.Token u w ps n} {y : h.Token u w' qs m}
    {f} (a : Arc x y f) (hf : IsSplitEpi f) (hx : M.Done x) : M.Done y := by
  obtain ⟨⟨⟨g,e⟩⟩⟩ := hf
  unfold Done
  exact e ▸ M.forward a hx g

lemma done_iff {qs} {x : h.Token u w ps n} {y : h.Token u w' qs m}
    {f} (a : Arc x y f) [IsIso f] :
    M.Done x ↔ M.Done y :=
  ⟨M.done_of_epi a inferInstance,M.back a inferInstance⟩

lemma empty [IsEmpty I] : M.Hit u w ps n := by
  intro x
  have e : 𝟙 x.obj = 0 := VP.Hom.ext (fun p => isEmptyElim p.1)
  unfold Done
  exact e.symm ▸ (M.seen x).zero_mem

private lemma total_ok (x : h.Token u w [] n)
    (β : I → Type) [∀ i, Fintype (β i)]
    (hb : ExpLin u (fun i => Fintype.card (β i))) (g) :
    ∃ f : x.obj ⟶ x.obj, ∀ i d, f.raw (i,d) = x.total β g i d := by
  classical
  let b (p : I × Cab k) := β p.1
  have fit : (h.wx u).b.Batch b := (hb.moderate.comp Prod.fst).scaled _
  let e (q : Σ p, b p) : (Σ i, β i) × Cab k := (⟨q.1.1,q.2⟩,q.1.2)
  let m := x.cmp (Sigma.fst (β := β)) (.refl _)
  let g' : (VP.fan b).obj x.obj ⟶ (VP.fan b).obj x.obj :=
    (VP.reindex e).map (m.hom ≫ g ≫ m.inv)
  exact ⟨(VP.adj fit).sum g', fun i d => VP.adj_sum_raw fit g' (i,d)⟩

lemma batch_exists (x : h.Token u w [] n)
    (β : I → Type) [∀ i, Fintype (β i)]
    (hb : ExpLin u (fun i => Fintype.card (β i))) {g}
    (hg : g ∈ M.seen (x.sig β)) :
    ∃ f ∈ M.seen x, ∀ i d, f.raw (i,d) = x.total β g i d := by
  obtain ⟨f, ht⟩ := total_ok x β hb g
  exact ⟨f, M.batch x β hb hg ht, ht⟩

lemma partition (x : h.Token u w [] n)
    {J : Type*} [Finite J] (q : I → J)
    (a : ∀ {K : Type} (r : K → I) (j : J), (∀ b, q (r b) = j) → M.Done (x.pullOnly r)) :
    M.Done x := by
  classical
  let β (j : J) (i : I) := { _b : Unit // q i = j }
  have hb j : ExpLin u (fun i => Fintype.card (β j i)) := by
    refine (ExpLin.const u 1).of_le' (fun i => ?_)
    simpa using Fintype.card_le_one_iff_subsingleton.mpr
      (inferInstance : Subsingleton (β j i))
  have go (j : J) := M.batch_exists x _ (hb j) (a Sigma.fst j (fun p => p.2.2))
  choose f mem eq using go
  have := Fintype.ofFinite J
  unfold Done
  suffices ∑ j, f j = 𝟙 _ by exact this ▸ (M.seen x).sum_mem (fun j _ => mem j)
  refine VP.Hom.ext ?_
  rintro ⟨i,d⟩
  simp only [VP.Hom.raw_sum,eq, Token.total, Category.id_comp, Iso.hom_inv_id, VP.Hom.raw_id]
  rw [Finset.sum_eq_single_of_mem (q i) (Finset.mem_univ _)]
  · let : Unique (β (q i) i) := ⟨⟨⟨(),rfl⟩⟩, fun _ => Subsingleton.elim ..⟩
    rw [Fintype.sum_unique]
    rfl
  · intro j _ ne
    have : IsEmpty (β j i) := ⟨fun a => ne a.2.symm⟩
    exact Finset.sum_eq_zero (fun b _ => isEmptyElim b)

end Memo

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
