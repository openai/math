module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Flatten
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Width
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Hut
open Sheet C09 Weaver

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]
variable {A : Atom I} {A' : Atom I'} {B : Atom J} {f : I ↪ J} {f' : I' ↪ J}
variable (h : Hut W G a) (x : NW) (t : I ↪ ℕ) (u : J ↪ ℕ) (e : AtomEmb f A B)

/-- Inclusion of leaves. -/
def lift : A.Leaf x.n ↪ B.Leaf x.n :=
  ((f.sumMap e.spr).prodMap (.refl _)).sumMap e.ind

section
omit [Fintype J]

lemma range_lift_anc (i k) :
    Sum.inl (.inl i, k) ∈ Set.range (lift x e) ↔ i ∈ Set.range f := by
  simp [Set.mem_range, Sum.exists, lift]

lemma range_lift_spr (j k) :
    Sum.inl (.inr j, k) ∈ Set.range (lift x e) ↔ j ∈ Set.range e.spr := by
  simp [Set.mem_range, Sum.exists, lift]

lemma range_lift_ind (k) : Sum.inr k ∈ Set.range (lift x e) ↔ k ∈ Set.range e.ind := by
  simp [Set.mem_range, Sum.exists, lift]

lemma front_lift : front x B ∘ lift x e = front x A := by
  funext i
  rcases i with _|k
  · rfl
  change initial (B.ind (e.ind k)).h = _
  rw [e.verts]
  rfl

end

lemma width_lift : (h.c x u B).width ∘ lift x e = (h.c x t A).width := by
  funext i
  rcases i with (⟨(_|j),_⟩|k)
  · rfl
  · exact congrFun (e.pins.sprWidth rate j) x
  change rate.indWidth (B.ind (e.ind k)) x = rate.indWidth (A.ind k) x
  rw [e.verts, rate.indWidth_map]

lemma pull_lift (p : e.Preserving) :
    (h.c x u B).pull (lift x e) = h.c x (f.trans u) A := by
  refine Cloth.ext ?_ (h.width_lift x (f.trans u) u e)
  ext i
  rcases i with (⟨(_|j),_⟩|k)
  · rfl
  · change Foliage.color (.spr (B.tint (e.spr j))) _ = _
    rw [p.tint]; rfl
  change Foliage.color (.ind (B.ink (e.ind k))) _ = _
  rw [p.ink]; rfl

omit [Fintype J] in
lemma edge_lift :
    ((B.leafEdges x).profile G).submatrix (lift x e) = (A.leafEdges x).profile G := by
  have m (i j) : B.spr.mat (f i) (e.spr j) = A.spr.mat i j := e.pins.mat_at i j
  apply Edges.ext
  rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
    simp [lift, Atom.leafEdges, Atom.waves, e.edges, m, e.verts, Ind.ask_map]

omit [Fintype J] in
lemma fins_lift (p) :
    fins G (B.probe x p) ∘ lift x e = fins G (A.probe x (p ∘ f)) := by
  funext i
  rcases i with (⟨(_|_),_⟩|_) <;> rfl

lemma q_emb (p) (he : e.Preserving) :
    h.q x u B p ≤ h.q x (f.trans u) A (p ∘ f) * (W.νη.ob ((h.kit x).boardRest u e)).full := by
  let g := Function.Embedding.subtype (· ∉ Set.range (lift x e))
  have b : ((h.c x u B).pull g).canopy (front x B ∘ g) = (h.kit x).boardRest u e := by
    classical
    have rg z : z ∈ Set.range g ↔ z ∉ Set.range (lift x e) := by simp [g]
    apply h.canopy_pull
    · intros; rw [rg, range_lift_anc]; simp [offRange]
    · intros; rw [rg, range_lift_spr]; simp [offRange]
    · intros; rw [rg, range_lift_ind]; simp [offRange]
  have l := (h.c x u B).qsec_le_split (front x B) ((B.leafEdges x).profile G)
    (fins G (B.probe x p)) (dividesCompl (lift x e))
  rw [b, h.pull_lift x u e he, front_lift, edge_lift, fins_lift] at l
  exact l

lemma q_iso (p) (surj : Function.Surjective f) (he : e.Full) :
    h.q x u B p = (W.νη.arr ((h.kit x).boardMap t u e)).map (h.q x t A (p ∘ f)) := by
  let d : A.Leaf x.n ↪ ℝ :=
    (h.c x (f.trans u) (A.recolor (e.spr.trans B.tint) (e.ind.trans B.ink))).color
  have eq : (h.c x u B).pull (lift x e) = (h.c x t A).recolor d := by
    refine Cloth.ext ?_ (h.width_lift x t u e)
    ext i
    rcases i with (⟨(_|_),_⟩|_) <;> rfl
  have r : Function.Surjective (lift x e) := by
    rintro (⟨(i|j),_⟩|k)
    · exact (range_lift_anc ..).mpr (surj i)
    · exact (range_lift_spr ..).mpr (he.spr j)
    · exact (range_lift_ind ..).mpr (he.ind k)
  have tr : (h.c x t A).transfer (front x A) (front x A) d =
      (h.kit x).boardMap t u e :=
    h.transfer_retag ..
  rw [q, q, ← tr, (h.c x t A).transfer_qsec _ _ _ _ _ (fun _ => le_rfl),
    (h.c x u B).qsec_reindex _ _ _ r, eq, front_lift, edge_lift, fins_lift]

lemma atom_emb (he : e.Preserving) :
    (h.kit x).atom u B ≤ (h.kit x).atom (f.trans u) A * ((h.kit x).boardRest u e).full := by
  apply (W.νη.cut_le_cutT (h.atom_le ..) ?_).mp
  · rw [W.νη.cut_mul, h.atom, h.atom, W.νη.cut_fullT]
    exact h.q_emb x u e 0 he
  · rw [(h.kit x).board_emb u he, Ob.full_mul]
    exact mul_le_mul' (h.atom_le ..) le_rfl

lemma eq_atom {C : W.N.Cut} (l : C ≤ ((h.kit x).board u B).full)
    (z : h.q x u B 0 = W.νη.cut C) :
    (h.kit x).atom u B = C := by
  rw [← h.atom] at z
  rw [← W.nCut_νη (h.atom_le ..), z, W.nCut_νη l]

lemma atom_iso (surj : Function.Surjective f) (he : e.Full) :
    (h.kit x).atom u B = ((h.kit x).boardMap t u e).map ((h.kit x).atom t A) := by
  have m := (h.kit x).boardMap_full t u surj he
  apply h.eq_atom
  · rw [← m.tgt]
    exact Arr.map_le_full ..
  · rw [W.νη.cut_mapT, h.atom]
    · exact h.q_iso x t u e 0 surj he
    · rw [m.src]
      exact h.atom_le ..

variable (e' : AtomEmb f' A' B)

omit [Fintype J] in
lemma divides_lift (s : AtomSplit e e') : Divides (lift x e) (lift x e') where
  disj := by
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
      simp [lift, s.anc.disj, s.spr.disj, s.ind.disj]
  cover := by
    rintro (⟨(i|i),_⟩|i)
    · rw [range_lift_anc, range_lift_anc]; exact s.anc.cover _
    · rw [range_lift_spr, range_lift_spr]; exact s.spr.cover _
    · rw [range_lift_ind, range_lift_ind]; exact s.ind.cover _

omit [Fintype J] in
lemma edge_cross (s : AtomSplit e e') (i j) :
    B.leafEdges x (lift x e i) (lift x e' j) = 0 := by
  have a i : f i ∉ Set.range f' := fun ⟨j,h⟩ => s.anc.disj i j h.symm
  have b j : f' j ∉ Set.range f := fun ⟨i,h⟩ => s.anc.disj i j h
  have m i j : B.spr.mat (f i) (e'.spr j) = 0 := e'.pins.mat_off (a i) j
  have m' i j : B.spr.mat (f' i) (e.spr j) = 0 := e.pins.mat_off (b i) j
  rcases i with (⟨(_|_),_⟩|_) <;> rcases j with (⟨(_|_),_⟩|_) <;>
    simp [Atom.leafEdges, Atom.waves, lift, s.cross, m, m', e.verts, e'.verts,
      Ind.ask_off _ _ (a _), Ind.ask_off _ _ (b _)]

lemma q_split (p) (s : AtomSplit e e') (he : e.Preserving) (he' : e'.Preserving) :
    h.q x u B p = h.q x (f.trans u) A (p ∘ f) * h.q x (f'.trans u) A' (p ∘ f') := by
  rw [q, (h.c x u B).qsec_split _ _ _ (divides_lift x e e' s),
    h.pull_lift x u _ he, h.pull_lift x u _ he', front_lift, front_lift,
    edge_lift, edge_lift, fins_lift, fins_lift]
  · rfl
  · simp [edge_cross x e e' s]

lemma atom_split (s : AtomSplit e e') (he : e.Preserving) (he' : e'.Preserving) :
    (h.kit x).atom u B =
      (h.kit x).atom (f.trans u) A * (h.kit x).atom (f'.trans u) A' := by
  apply h.eq_atom
  · rw [(h.kit x).board_split u s.anc s.toAuxSplit he he', Ob.full_mul]
    exact mul_le_mul' (h.atom_le ..) (h.atom_le ..)
  · rw [W.νη.cut_mul, h.atom, h.atom]
    exact h.q_split x u e e' 0 s he he'

lemma atom_free (m : A.spr.mat = 0) (v : ∀ k, (A.ind k).ask = 0) (b : A.bg = 0) :
    (h.kit x).atom t A = ((h.kit x).board t A).full := by
  apply h.eq_atom x t le_rfl
  have E : (A.leafEdges x).profile G = 0 := by
    apply Edges.ext
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;>
      simp [Atom.leafEdges, Atom.waves, m, v, b]
  rw [q, E, Atom.probe_zero, fins_zero, Cloth.qsec_free, h.canopy, W.νη.cut_fullT]

end OAI.NumberTheory.BSD.RADCOM.C10.Hut
