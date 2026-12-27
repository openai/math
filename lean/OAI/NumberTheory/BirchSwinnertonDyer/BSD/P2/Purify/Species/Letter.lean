module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume

/-!
The one-letter species and its tensor powers. We realize labels as
cuts, compatibly with extending the index set. And compare finite
lattice terms with the model.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat FM

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {X : C} [System X]

variable (X) in
lemma len_seed [Equivariant X] : len (seed (El X)) = System.t X := by
  let u : Unique (Shape.letter.fiber (Finset.range 1)) := {
    default := ⟨(0 : ℕ), by simp⟩
    uniq := by
      rintro ⟨i,hi⟩
      exact Subtype.ext (show @Eq ℕ i 0 by simpa using hi)
  }
  rw [Obj.len_top (seed (El X)) rfl rfl 1 (fun i => Finset.card_singleton _) u]
  simp [wt]

variable {I J : Type} [Finite I] [Finite J]
/-- On a lattice term's length in the model, only the shape of the
placements matters. -/
lemma exchange_term
    (a : LatTerm (Sym X I)) (p q : I → ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    size (a.eval (fun v => System.model (v.rename p))) =
    size (a.eval (fun v => System.model (v.rename q))) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q hp hq
  have ha : ∃ b : Fml (SysLab X) Unit, ∀ m : SysLab X → Subobject X,
      b.eval m = PCut.copies Unit (a.eval (fun v => m (v.rename p))) := by
    induction a with
    | atom v =>
      exact ⟨.label () (v.rename p), fun m => by
        simp only [LatTerm.eval, Fml.eval]
        apply PCut.rows_ext
        intro; simp; exact ⟨fun h _ => h, fun h => h ()⟩⟩
    | inf a b ih jh =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨.inf a b, by simp [ha, hb]⟩
    | sup a b ih jh =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨.sup a b, by simp [ha, hb]⟩
  obtain ⟨b,hb⟩ := ha
  have he : σ ∘ p = q := funext hσ
  simpa [hb, he] using (System.exchange b σ).symm


lemma coded_labels {S : Shape} (L : S → SysLab X)
    (hs : ∀ k, (L k).axes ⊆ S.supp k)
    (hm : ∀ σ k, L (S.move σ k) = (L k).rename σ) :
    Coded (fun x => ∀ k, x k ∈ System.model (L k)) := by
  refine ⟨fun σ s => conj fun k => PCut.label k (System.model ((L k.val).rename σ)),
    fun s => Pattern.all (fun k : S.fiber s =>
      Pattern.label k (L k) ((hs k).trans (by rw [k.property]))), ?_⟩
  intro σ _ x
  simp only [mem_conj, PCut.rows_label, Rows.mem_label, Arr.block, ← hm]
  constructor
  · exact fun h _ _ => h _
  · intro h k
    obtain ⟨j,rfl⟩ := (S.move σ).surjective k
    exact h _ ⟨j,rfl⟩

local notation "M" => El X

def del (l : Sym X I) : Cut M (powers M I).shape where
  pred x := ∀ k, x k ∈ System.model (l.rename ((coord M).symm k))
  proof := by
    apply coded_labels
    · rintro k
      obtain ⟨p,rfl⟩ := (coord M).surjective k
      rw [Equiv.symm_apply_apply, Lab.axes_rename]
      rintro _ ⟨i,-,rfl⟩
      exact (supp_coord ..).mpr ⟨_,rfl⟩
    · intro σ k
      obtain ⟨p,rfl⟩ := (coord M).surjective k
      rw [move_coord, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Lab.rename_rename]

def letter (l : Sym X I) : Subobject (powers M I) :=
  writeCut _ ((powers M I).num ⊓ del l) (by rw [den_powers]; exact bot_le) inf_le_left

lemma mem_letter (l : Sym X I) (x) :
    x ∈ readCut (letter l) ↔ x ∈ (powers M I).num ∧
      ∀ p, x (coord M p) ∈ System.model (l.rename p) := by
  rw [letter, read_write]
  refine and_congr_right fun _ => ?_
  change (∀ k, _) ↔ _
  rw [← (coord M).forall_congr_right]
  simp only [Equiv.symm_apply_apply]

open Classical

lemma reads_num :
    Reads (powers M I).num
      (fun k => if Function.Injective ((coord M).symm k) then ⊤ else ⊥) := by
  intro x
  rw [← (coord M).forall_congr_right, mem_num]
  exact forall_congr' fun p => by by_cases h : Function.Injective p <;> simp [h]

lemma reads_eval (a : LatTerm (Sym X I)) :
    Reads (readCut (a.eval letter))
      (fun k => if Function.Injective ((coord M).symm k) then
        a.eval (fun l => System.model (l.rename ((coord M).symm k))) else ⊥) := by
  induction a with
  | atom l =>
    rw [LatTerm.eval, letter, read_write]
    have L : Reads (del l) (fun k => System.model (l.rename ((coord M).symm k))) := fun _ => Iff.rfl
    convert reads_num.inf L using 1
    funext; split <;> simp
  | inf a b ih jh =>
    rw [LatTerm.eval, readCut_inf]
    convert ih.inf jh using 1
    funext; split <;> simp
  | sup a b ih jh =>
    rw [LatTerm.eval, readCut_sup]
    convert ih.sup jh using 1
    funext; split <;> simp

lemma size_eval [Equivariant X] (p : I ↪ ℕ) (a : LatTerm (Sym X I)) :
    size (a.eval letter) = len (powers M I) * size (a.eval (fun l => System.model (l.rename p))) := by
  apply Reads.ratio den_powers (reads_eval a) reads_num
  intro k
  by_cases h : Function.Injective ((coord M).symm k)
  · simpa [h, size_top] using exchange_term a _ _ h p.injective
  · simp [h]

open MonoidalCategory tensorPi

section
variable {A B : Obj (El X)}

lemma read_push_iso (e : A ≅ B) (hd : A.den = ⊥) (S : Subobject A) {x y}
    (h : e.hom.r x y) :
    x ∈ readCut S ↔ y ∈ readCut (Subobject.push e.hom S) := by
  rw [Subobject.push, Graph.read_image]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w, x,hw,h⟩
  · rintro ⟨w,z,hz,hy⟩
    have : x-z ∈ A.den := by
      rw [← Graph.ker_mono e.hom]
      change e.hom.r (x-z) 0
      simpa using e.hom.code.sub h hy
    rw [hd, Cut.mem_bot, sub_eq_zero] at this
    subst z
    exact ⟨w,hz⟩

lemma read_tensor (hd : A.den = ⊥) (he : B.den = ⊥) (S : Subobject A) :
    readCut (S.tensor (⊤ : Subobject B)) = (readCut S).box B.num := by
  rw [Subobject.tensor_top, Subobject.fmap_eq_mk]
  erw [readCut_mk]
  exact (Tensor.ran_wr S.arrow B).trans (by erw [den_tensor hd he, sup_bot_eq];rfl)

end


lemma inflate_letter (f : I ↪ J) (l : Sym X I) :
    Subobject.inflate f (fun _ => seed M) (letter l) = letter (l.rename f) := by
  obtain ⟨v,A,T⟩ := take_coord M f
  apply readCut_injective
  refine Cut.ext fun x => ?_
  by_cases hx : x ∈ (powers M J).num
  swap
  · exact iff_of_false (fun h => hx (readCut_le _ h)) (fun h => hx (readCut_le _ h))
  rw [read_push_iso (take f _) den_powers _ (A hx),
    Subobject.push_inflate_take]
  erw [read_tensor den_powers den_powers, mem_letter]
  have Hy : v.sel x ∈ (powers M I).num.box (powers M (Rest f)).num := A.mem hx

  have e (p : J → ℕ) :
      (v.sel x).col (coord M (p ∘ (Subtype.val : Rest f → _))) (coord M (p ∘ f)) =
        x (coord M p) := congrArg x (T p)
  constructor
  · intro h
    refine ⟨hx, fun p => ?_⟩
    rw [Lab.rename_rename, ← e]
    exact ((mem_letter ..).mp (h.col _)).2 _
  · rintro ⟨_, h⟩
    refine ⟨fun j => (mem_letter ..).mpr ⟨Hy.col j, fun a => ?_⟩, Hy.row, Hy.overlap⟩
    obtain ⟨b,rfl⟩ := (coord M).surjective j
    let p := Sum.elim a b ∘ (withRest f).symm
    have ha : p ∘ f = a := funext fun i =>
      congrArg (Sum.elim a b) ((withRest f).symm_apply_apply (.inl i))
    have hb : p ∘ Subtype.val = b := funext fun i =>
      congrArg (Sum.elim a b) ((withRest f).symm_apply_apply (.inr i))
    erw [←ha,←hb,e,←Lab.rename_rename]
    exact h p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
