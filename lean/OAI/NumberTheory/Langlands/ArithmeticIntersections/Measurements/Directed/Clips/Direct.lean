module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Direct sum with ports

Paper 1 `measurements:D:prices`(2), given fitting direct sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

abbrev team (s : Shape) (I : Type) [Finite I] : Bank :=
  ⟨s, fun _ => I, fun _ => inferInstance⟩

structure Chorus (C : Ac.{0}) (I : Type) [Finite I] where
  shape : Shape
  time : shape.pos → ℝ
  cells : (team shape I).Cells C
  piles : Piles (team shape I) cells

variable {p : Price C H} {I : Type} [Finite I]

namespace Chorus

open CategoryTheory.Langlands

variable (A : Chorus C I)

abbrev ports := A.piles.ports A.time
abbrev wire (i : I) := (team A.shape I).ports (fun j => A.cells j i) A.time

abbrev proj (i : I) : Mor A.ports.obj (A.wire i).obj :=
  A.shape.map fun j => (A.piles j).proj i

abbrev incl (i : I) : Mor (A.wire i).obj A.ports.obj :=
  A.shape.map fun j => (A.piles j).incl i

abbrev Ready (p : Price C H) (good : C → Prop) (A : Chorus C I) :=
  A.piles.Fitting p good 0

theorem plain (hp : p.Law good) (h : A.Ready p good) (i : I) :
    Plain p good A.ports (A.wire i) (A.proj i) (A.incl i) :=
  Plain.shape hp _ (fun j => (h j).obj) (fun j => (h j).blocks i)
    (fun j => by simpa using (h j).proj i) (fun j => by simpa using (h j).incl i)
    (fun j => (A.piles j).diag i)

abbrev bank := team A.shape I
abbrev pin (i : I) : A.bank.labels := fun _ => i
abbrev projector := A.piles.moving A.piles

private theorem zero {s : Shape} {x y : s.pos → C}
    {f : ∀ i, Mor (x i) (y i)} {i} (h : f i = 0) : s.map f = 0 := by
  induction s with
  | one => exact nomatch i
  | leaf => exact h
  | pair s t l r =>
    rw [Shape.map_pair]
    rcases i with (i|i)
    · rw [l (i := i), zero_tMap]; exact h
    · rw [r (i := i), tMap_zero]; exact h

open Classical in
theorem projector_proj (j : A.bank.labels) (i) :
    A.projector j ≫ₐ A.proj i = if j = A.pin i then A.proj i else 0 := by
  unfold projector Piles.moving proj
  rw [← Shape.map_seq]
  split
  · rename_i h
    subst j
    congr 1
    funext a
    unfold select pin
    rw [Mor.seq_assoc,(A.piles a).diag,Mor.seq_aid]
  · rename_i h
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    apply zero (i := b)
    unfold select
    rw [Mor.seq_assoc,(A.piles b).off hb,Mor.seq_zero]

open Classical in
theorem incl_projector (j : A.bank.labels) (i) :
    A.incl i ≫ₐ A.projector j = if j = A.pin i then A.incl i else 0 := by
  unfold projector Piles.moving incl
  rw [← Shape.map_seq]
  split
  · rename_i h
    subst j
    congr 1
    funext a
    unfold select pin
    rw [← Mor.seq_assoc,(A.piles a).diag,Mor.aid_seq]
  · rename_i h
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    apply zero (i := b)
    unfold select
    rw [← Mor.seq_assoc,(A.piles b).off hb.symm,Mor.zero_seq]

variable (B : Chorus C I) {L : I → Type} {K : Type}

abbrev Vecs (A B : Chorus C I) (L : I → Type) :=
  ∀ i, L i → Mor (A.wire i).obj (B.wire i).obj

def pad (f : Vecs A B L) (i) (l : L i) : Mor A.ports.obj B.ports.obj :=
  A.proj i ≫ₐ f i l ≫ₐ B.incl i

open Classical in
def paste (f : Vecs A B L) (e : (Σ i, L i) → K) (k : K) : Mor A.ports.obj B.ports.obj :=
  ∑ᶠ z, if e z = k then pad A B f z.1 z.2 else 0

abbrev mark (e : (Σ i, L i) → K) (z : Σ i, L i) : Bank.Rows A.bank B.bank K :=
  (A.pin z.1, e z, B.pin z.1)

variable [∀ i, Finite (L i)] {f : Vecs A B L}

open Classical in
private theorem stamp_paste (e : (Σ i, L i) → K) (m) :
    stamp A.piles.base B.piles.base (paste A B f e) m =
      ∑ᶠ z, if mark A B e z = m then pad A B f z.1 z.2 else 0 := by
  obtain ⟨i,k,j⟩ := m
  change A.projector i ≫ₐ paste _ _ _ _ k ≫ₐ B.projector j = _
  let := Fintype.ofFinite (Σ i, L i)
  simp only [paste, finsum_eq_sum_of_fintype, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [mark, Prod.mk.injEq]
  split
  · rename_i h
    rw [pad, Mor.seq_assoc, Mor.seq_assoc, incl_projector, ← Mor.seq_assoc, projector_proj]
    simp only [show A.pin z.1 = i ↔ _ from eq_comm, show B.pin z.1 = j ↔ _ from eq_comm]
    by_cases hi : i = A.pin z.1 <;> by_cases hj : j = B.pin z.1 <;>
      simp [hi, hj, h]
  · rename_i h; simp [h]

def Hit (z : H × ℝ) : Prop := ∃ a, z = (0,A.time a)

omit [Tensor C] in
theorem on_hit {w : Finset (H × ℝ)} (h : A.ports.On w) {z} (hz : A.Hit z) : z ∈ w := by
  obtain ⟨a,rfl⟩ := hz
  exact h a

abbrev marksAt (H : Type) [Zero H] := A.bank.pinsAt H A.time

omit [Tensor C] in
theorem pins (z : H × ℝ) (i j) :
    (A.marksAt H).eqAt z (A.pin i) (A.pin j) ↔ (A.Hit z → i = j) := by
  unfold marksAt Bank.pinsAt Bank.sites
  rw [pins_eq]
  exact ⟨fun h ⟨_,e⟩ => h _ e, fun h a e => h ⟨a,e⟩⟩

variable {w : Finset (H × ℝ)} {F : ∀ i, Format (H × ℝ) (L i)} {s : ∀ i, L i → ℝ}
  {G : Format (H × ℝ) K} {e : (Σ i, L i) → K}

structure Tagged (w : Finset (H × ℝ)) (A B : Chorus C I)
    (F : ∀ i, Format (H × ℝ) (L i)) (G : Format (H × ℝ) K) (e : (Σ i, L i) → K) : Prop where
  ne : w.Nonempty
  input : A.ports.On w
  output : B.ports.On w
  src : ∀ i, (F i).On w
  dst : G.On w
  same : ∀ z i a b, G.eqAt z (e ⟨i,a⟩) (e ⟨i,b⟩) ↔ (F i).eqAt z a b
  cover : ∀ z ∈ w, A.Hit z ∨ B.Hit z ∨ ∀ u v, G.eqAt z (e u) (e v) → u.1 = v.1

omit [Tensor C] [∀ i, Finite (L i)] in
theorem tagged (h : Tagged w A B F G e) (z u v) :
    ((A.marksAt H).prod (G.prod (B.marksAt H))).eqAt z (mark A B e u) (mark A B e v) ↔
      (Format.direct w h.ne F h.src).eqAt z u v := by
  simp only [Format.prod_eqAt, mark, pins]
  by_cases hz : z ∈ w
  · constructor
    · rintro ⟨ha,hg,hb⟩
      have eq : u.1 = v.1 := by
        rcases h.cover z hz with (k|k|k)
        · exact ha k
        · exact hb k
        · exact k u v hg
      rcases u with ⟨i,_⟩; rcases v with ⟨j,_⟩; change i = j at eq; subst j
      exact fun _ => ⟨i, _, _, rfl, rfl, (h.same ..).mp hg⟩
    · intro hd
      obtain ⟨_,_,_,rfl,rfl,k⟩ := hd hz
      exact ⟨fun _ => rfl, (h.same ..).mpr k, fun _ => rfl⟩
  · exact iff_of_true
      ⟨fun a => (hz (A.on_hit h.input a)).elim, h.dst hz .., fun b => (hz (B.on_hit h.output b)).elim⟩
      (fun k => (hz k).elim)

variable (hp : p.Law good) (ha : A.Ready p good) (hb : B.Ready p good)
  (hf : ∀ i, Allowed good (A.wire i) (B.wire i) (F i) (s i) (f i))
include hp ha hb hf

/-- Core direct sum formula. Direct sum on ports (in wires), with additional
tagging on small legs; every site in `w` gets a tag in at least one of these
ways. -/
theorem tagged_price [Finite K] (h : Tagged w A B F G e)
    {t} (ht : G.LocalSum t) (hs : ∀ i l, t (e ⟨i,l⟩) = s i l) :
    Allowed good A.ports B.ports G t (paste A B f e) ∧
      p.val A.ports B.ports G t (paste A B f e) =
        Tensor.soft (p.width w)
          (fun i => p.val (A.wire i) (B.wire i) (F i) (s i) (f i)) := by
  classical
  have ga : A.ports.Good good := fun i => (ha i).obj
  have gb : B.ports.Good good := fun i => (hb i).obj
  have ok i : Allowed good A.ports B.ports (F i) (s i) (pad A B f i) :=
    Plain.insert (A.plain hp ha i) (B.plain hp hb i) (hf i)
  have tag : Allowed good A.ports B.ports G t (paste A B f e) := by
    refine ⟨ga,gb,ht,fun k => Runs.finsum fun z => ?_⟩
    split
    · exact (ok z.1).runs _
    · exact .zero _ _
  refine ⟨tag,?_⟩
  have step i : p.val A.ports B.ports (F i) (s i) (pad A B f i) =
      p.val (A.wire i) (B.wire i) (F i) (s i) (f i) :=
    Plain.price hp (A.plain hp ha i) (B.plain hp hb i) (hf i)
  simp_rw [← step]
  rw [← hp.direct w h.ne h.src ga gb h.input h.output ok]
  refine (boosted_zero _ _ hp ha hb tag).symm.trans ?_
  unfold boosted
  have dir : Allowed good A.ports B.ports (.direct w h.ne F h.src) (fun z => s z.1 z.2)
      (fun z => pad A B f z.1 z.2) :=
    ⟨ga,gb,.direct w h.ne h.src fun i => (hf i).scores, fun z => (ok z.1).runs _⟩
  have inj : Function.Injective (mark A B e) := fun x y d =>
    (Format.direct w h.ne F h.src).sep fun z => (tagged A B h z x y).mp (by rw [d])
  refine hp.pad dir (mark A B e) inj (tagged A B h) ?_ ?_ ?_ ?_
  · exact (A.piles.cipher _ hp ha ha _).read.scores.prod
      (ht.prod (B.piles.cipher _ hp hb hb _).write.scores)
  · rintro ⟨i,l⟩
    simp [Bank.charge,Bank.score,hs]
  · intro z
    rw [stamp_paste]
    let := Fintype.ofFinite (Σ i, L i)
    simp [inj.eq_iff, finsum_eq_sum_of_fintype]
  · intro m hm
    rw [stamp_paste]
    simp [show ∀ z, mark A B e z ≠ m from fun z d => hm ⟨z,d⟩]

/-- Direct sum with at least one small site; `u` = small sites,
`w` = all sites. -/
theorem direct (u : Finset (H × ℝ)) (hne : u.Nonempty) (hu : ∀ i, (F i).On u)
    (hw : ∀ z, z ∈ w ↔ A.Hit z ∨ B.Hit z ∨ z ∈ u) :
    let F' := Format.direct u hne F hu
    let s' := fun z : Σ i, L i => s z.1 z.2
    let f' := fun z : Σ i, L i => pad A B f z.1 z.2
    Allowed good A.ports B.ports F' s' f' ∧
      p.val A.ports B.ports F' s' f' =
        Tensor.soft (p.width w)
          (fun i => p.val (A.wire i) (B.wire i) (F i) (s i) (f i)) := by
  intro F' s' f'
  have sub : u ⊆ w := fun z h => (hw z).mpr (.inr (.inr h))
  have tag : Tagged w A B F F' id :=
    { ne := hne.mono sub
      input := fun i => (hw _).mpr (.inl ⟨i,rfl⟩)
      output := fun i => (hw _).mpr (.inr (.inl ⟨i,rfl⟩))
      src := fun i => (hu i).mono sub
      dst := (Format.on_direct ..).mono sub
      same := Format.direct_eqAt_same u hne F hu
      cover := fun z hz =>
        ((hw z).mp hz).imp_right fun h => h.imp_right fun k x y =>
          Format.direct_eqAt_tag _ _ _ _ _ x y k }
  have eq : f' = paste A B f id := by
    funext z
    let := Fintype.ofFinite (Σ i, L i)
    unfold paste
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single z]
    · simp [f']
    · exact fun _ _ h => ite_eq_right h
    · simp
  rw [eq]
  exact tagged_price A B hp ha hb hf tag (.direct _ _ _ fun i => (hf i).scores) (fun _ _ => rfl)

omit hf in
/-- Direct sum with no small sites. -/
theorem direct_wires (q : ∀ i, Mor (A.wire i).obj (B.wire i).obj)
    (hq : ∀ i, Runs (A.wire i) (B.wire i) (q i))
    (hne : w.Nonempty) (hw : ∀ z, z ∈ w ↔ A.Hit z ∨ B.Hit z) :
    let g := ∑ᶠ i, A.proj i ≫ₐ q i ≫ₐ B.incl i
    Runs A.ports B.ports g ∧
      p.cost A.ports B.ports g =
        Tensor.soft (p.width w) (fun i => p.cost (A.wire i) (B.wire i) (q i)) := by
  intro g
  let f : A.Vecs B (fun _ => Unit) := fun i _ => q i
  have ok i : Allowed good (A.wire i) (B.wire i)
      (Format.triv (X := H × ℝ)) 0 (f i) :=
    .trivial _ (fun j => (ha j).blocks i) (fun j => (hb j).blocks i) (hq i)
  let e := fun _ : (_ : I) × Unit => ()
  have tag : Tagged w A B (fun _ => .triv) .triv e :=
    ⟨hne, fun i => (hw _).mpr (.inl ⟨i,rfl⟩), fun i => (hw _).mpr (.inr ⟨i,rfl⟩),
      fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => .rfl,
      fun z hz => ((hw z).mp hz).imp_right Or.inl⟩
  have m := tagged_price A B hp ha hb ok tag (.const 0) (fun _ _ => rfl)
  have eq : paste A B f e = fun _ => g := by
    let E : ((_ : I) × Unit) ≃ I := ⟨Sigma.fst, fun i => ⟨i,()⟩, fun _ => rfl, fun _ => rfl⟩
    funext _
    simp only [paste, Subsingleton.elim (_ : Unit) (), ↓reduceIte]
    exact finsum_comp_equiv E (f := fun i => pad A B f i ())
  rw [eq] at m
  exact ⟨m.1.runs (),m.2⟩

end Chorus

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
