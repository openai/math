module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Iso

/-! Structural laws for block presentations. In particular products of
disjoint sums are disjoint sums of products, with no reindexing casts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable {s : Finset P}

namespace Box.Blocks

variable {b : L → Box P} {c : Box P}

def reindex (B : Blocks s b c) (f : M → L) (hf : Function.Injective f) :
    Blocks s (fun m => b (f m)) c where
  ne := B.ne
  on := B.on
  emb m := B.emb (f m)
  disjoint hp h := hf (B.disjoint hp h)

def transSigma {M : L → Type} {a : ∀ l, M l → Box P}
    (B : Blocks s b c) (A : ∀ l, Blocks s (a l) (b l)) :
    Blocks s (fun x : Σ l, M l => a x.1 x.2) c where
  ne := B.ne
  on := B.on
  emb x := ((A x.1).emb x.2).trans (B.emb x.1)
  disjoint := by
    rintro ⟨l,m⟩ ⟨l',m'⟩ i j p hp h
    change c.fmt.agrees p (B.emb l ((A l).emb m i)) (B.emb l' ((A l').emb m' j)) at h
    have e := B.disjoint hp h
    subst l'
    rw [(A l).disjoint hp ((B.emb l).agrees_iff.mp h)]

def pre {a : L → Box P} (B : Blocks s b c) (e : ∀ l, Emb (a l) (b l)) :
    Blocks s a c where
  ne := B.ne
  on := B.on
  emb l := (e l).trans (B.emb l)
  disjoint hp h := B.disjoint hp h

def post {d : Box P} (B : Blocks s b c) (e : Emb c d) (hd : d.On s) :
    Blocks s b d where
  ne := B.ne
  on := hd
  emb l := (B.emb l).trans e
  disjoint hp h := B.disjoint hp (e.agrees_iff.mp h)

def prodRight (B : Blocks s b c) {d : Box P} (hd : d.On s) :
    Blocks s (fun l => (b l).prod d) (c.prod d) where
  ne := B.ne
  on := B.on.prod hd
  emb l := (B.emb l).prod (.id _)
  disjoint hp h := B.disjoint hp h.1

def pi [Finite L] {M : L → Type} {a : ∀ l, M l → Box P}
    (hs : s.Nonempty) (A : ∀ l, Blocks s (a l) (b l)) :
    Blocks s (fun m : ∀ l, M l => Box.pi fun l => a l (m l)) (Box.pi b) where
  ne := hs
  on := pi_on fun l => (A l).on
  emb m := .pi fun l => (A l).emb (m l)
  disjoint hp h := funext fun l => (A l).disjoint hp (h l)

def push (B : Blocks s b c) [DecidableEq Q] (f : P → Q) :
    Blocks (s.image f) (fun l => (b l).push f) (c.push f) where
  ne := B.ne.image _
  on := Format.On.map B.on fun _ h => Finset.mem_image_of_mem _ h
  emb l := (B.emb l).push f
  disjoint hp h := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact B.disjoint hx (h _ rfl)

end Box.Blocks

namespace Ten.IsStack

section
variable [Zero K] {t : L → Ten P K} {u : Ten P K}

private theorem index_of_ne
    {B : Box.Blocks s (fun l => (t l).toBox) u.toBox}
    (hu : u.val = B.stack (fun l => (t l).val))
    {j} (h : u.val j ≠ 0) : ∃ l i, B.emb l i = j := by
  rw [hu] at h
  obtain ⟨⟨l,i⟩,e⟩ : j ∈ Set.range B.index :=
    by_contra fun hj => h (B.stack_of_not_mem _ hj)
  exact ⟨l,i,e⟩

theorem mk (B : Box.Blocks s (fun l => (t l).toBox) u.toBox)
    (h : ∀ l i, u.val (B.emb l i) = (t l).val i)
    (hs : ∀ j, u.val j ≠ 0 → ∃ l i, B.emb l i = j) :
    IsStack s t u :=
  ⟨B,B.eq_stack h fun j hj => by
    by_contra hn
    obtain ⟨l,i,e⟩ := hs j hn
    exact hj ⟨⟨l,i⟩,e⟩⟩

theorem ne (hu : IsStack s t u) : s.Nonempty := hu.choose.ne
theorem on (hu : IsStack s t u) : u.On s := hu.choose.on
theorem on_src (hu : IsStack s t u) (l) : (t l).On s := hu.choose.on_src _

theorem unit (hs : s.Nonempty) (hu : u.On s) :
    IsStack s (fun _ : Unit => u) u :=
  mk ⟨hs,hu,fun _ => .id _,fun _ _ => rfl⟩ (fun _ _ => rfl) (fun j _ => ⟨(),j,rfl⟩)

theorem reindex (hu : IsStack s t u) (f : M → L) (hf : Function.Injective f)
    (hc : ∀ l, (t l).NZ → l ∈ Set.range f) :
    IsStack s (fun m => t (f m)) u := by
  obtain ⟨B,e⟩ := hu
  refine mk (B.reindex f hf) (fun m i => ?_) ?_
  · rw [e]
    exact B.stack_apply _ (f m) i
  intro j hj
  obtain ⟨l,i,rfl⟩ := index_of_ne e hj
  rw [e,Box.Blocks.stack_apply] at hj
  obtain ⟨m,rfl⟩ := hc l ((t l).nz_iff.mpr ⟨i,hj⟩)
  exact ⟨m,i,rfl⟩

theorem equiv (hu : IsStack s t u) (e : M ≃ L) :
    IsStack s (fun m => t (e m)) u :=
  hu.reindex e e.injective fun l _ => e.surjective l

theorem ofIso {v : L → Ten P K} (hu : IsStack s t u) (e : ∀ l, Iso (t l) (v l)) :
    IsStack s v u := by
  obtain ⟨B,h⟩ := hu
  refine mk (B.pre fun l => (e l).symm.toEmb) (fun l i => ?_) ?_
  · rw [h]
    exact (B.stack_apply ..).trans ((e l).symm.val_eq i)
  intro j hj
  obtain ⟨l,i,rfl⟩ := index_of_ne h hj
  obtain ⟨x,rfl⟩ := (e l).symm.surjective i
  exact ⟨l,x,rfl⟩

theorem iso {v} (hu : IsStack s t u) (e : Iso u v) : IsStack s t v := by
  obtain ⟨B,h⟩ := hu
  refine mk (B.post e.toEmb ((e.on_iff _).mp B.on)) (fun l i => ?_) ?_
  · exact (e.val_eq (B.emb l i)).trans (by rw [h,Box.Blocks.stack_apply])
  intro j hj
  obtain ⟨x,rfl⟩ := e.surjective j
  rw [e.val_eq] at hj
  obtain ⟨l,i,rfl⟩ := index_of_ne h hj
  exact ⟨l,i,rfl⟩

theorem transSigma {A : L → Type} {v : ∀ l, A l → Ten P K}
    (hu : IsStack s t u) (ht : ∀ l, IsStack s (v l) (t l)) :
    IsStack s (fun x : Σ l, A l => v x.1 x.2) u := by
  obtain ⟨B,h⟩ := hu
  choose D hd using ht
  refine mk (B.transSigma D) ?_ ?_
  · rintro ⟨l,m⟩ i
    change u.val (B.emb l ((D l).emb m i)) = _
    rw [h,Box.Blocks.stack_apply,hd, Box.Blocks.stack_apply]
  intro j hj
  obtain ⟨l,i,rfl⟩ := index_of_ne h hj
  rw [h,Box.Blocks.stack_apply] at hj
  obtain ⟨m,k,rfl⟩ := index_of_ne (hd l) hj
  exact ⟨⟨l,m⟩,k,rfl⟩

theorem push [DecidableEq Q] (hu : IsStack s t u) (f : P → Q) :
    IsStack (s.image f) (fun l => (t l).push f) (u.push f) := by
  obtain ⟨B,h⟩ := hu
  exact ⟨B.push f,h⟩

theorem mapCoeff [Zero M] (hu : IsStack s t u) (f : K → M) (h0 : f 0 = 0) :
    IsStack s (fun l => (t l).mapCoeff f) (u.mapCoeff f) := by
  obtain ⟨B,h⟩ := hu
  refine mk B (fun l i => congrArg f (by rw [h,Box.Blocks.stack_apply])) ?_
  intro j hj
  exact index_of_ne h (fun e => hj ((congrArg f e).trans h0))

end

variable [CommMonoidWithZero K] {t : L → Ten P K} {u : Ten P K}

theorem mul_right (hu : IsStack s t u) {v : Ten P K} (hv : v.On s) :
    IsStack s (fun l => t l * v) (u*v) := by
  obtain ⟨B,h⟩ := hu
  refine mk (B.prodRight hv) ?_ ?_
  · rintro l ⟨i,j⟩
    change u.val (B.emb l i) * v.val j = (t l).val i * v.val j
    rw [h,Box.Blocks.stack_apply]
  rintro ⟨x,j⟩ hx
  obtain ⟨l,i,rfl⟩ := index_of_ne h (left_ne_zero_of_mul hx)
  exact ⟨l,(i,j),rfl⟩

theorem mul_left (hu : IsStack s t u) {v : Ten P K} (hv : v.On s) :
    IsStack s (fun l => v * t l) (v*u) :=
  ((hu.mul_right hv).iso (.mulComm ..)).ofIso fun _ => .mulComm ..

theorem mul {v : M → Ten P K} {w : Ten P K} (hu : IsStack s t u) (hw : IsStack s v w) :
    IsStack s (fun x : L × M => t x.1 * v x.2) (u*w) :=
  ((hu.mul_right hw.on).transSigma (fun l => hw.mul_left (hu.on_src l))).equiv
    (Equiv.sigmaEquivProd L M).symm

theorem pi [Finite L] {A : L → Type} {v : ∀ l, A l → Ten P K}
    (hs : s.Nonempty) (ht : ∀ l, IsStack s (v l) (t l)) :
    IsStack s (fun m : ∀ l, A l => Ten.pi fun l => v l (m l)) (Ten.pi t) := by
  choose D hd using ht
  refine mk (Box.Blocks.pi hs D) ?_ ?_
  · intro m i
    refine finprod_congr fun l => ?_
    change (t l).val ((D l).emb (m l) (i l)) = _
    rw [hd,Box.Blocks.stack_apply]
  intro x hx
  have : ∀ l, (t l).val (x l) ≠ 0 := by
    let := Fintype.ofFinite L
    rw [pi_val,finprod_eq_prod_of_fintype] at hx
    exact fun _ e => hx (Finset.prod_eq_zero (Finset.mem_univ _) e)
  choose m i h using fun l => index_of_ne (hd l) (this l)
  exact ⟨m,i,funext h⟩

theorem pow (hu : IsStack s t u) (n : ℕ) :
    IsStack s (fun x : Fin n → L => Ten.pi fun i => t (x i)) (u^n) :=
  pi hu.ne fun _ : Fin n => hu

end Ten.IsStack

namespace Ten

variable [Zero K] [One K]

theorem diag_val (s : Finset P) (I : Type) [Finite I] (x)
    [Decidable (∃ i, x = (fun _ : s => (i : I)))] :
    (diag K s I).val x = if ∃ i, x = fun _ => i then 1 else 0 := by
  dsimp [diag, Box.tensor]
  split <;> simp_all

theorem isStack_diag (K : Type) [Zero K] [One K] (hs : s.Nonempty) (I : Type) [Finite I] :
    IsStack s (fun _ : I => 1) (diag K s I) := by
  classical
  let B : Box.Blocks s (fun _ : I => Box.unit P) (diag K s I).toBox := {
    ne := hs
    on := Format.legs_on (fun q => q.property)
    emb i := Box.Emb.point (fun _ => i)
    disjoint := fun hp h => h ⟨_,hp⟩ rfl
  }
  refine IsStack.mk B ?_ ?_
  · intro i _
    rw [diag_val, _root_.ite_eq_left ⟨i,rfl⟩]
    rfl
  intro x hx
  rw [diag_val] at hx
  split at hx
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,(),rfl⟩
  · exact (hx rfl).elim

theorem isStack_wire (K : Type) [Zero K] [One K] [DecidableEq P]
    (p q : P) (I : Type) [Finite I] :
    IsStack {p,q} (fun _ : I => 1) (wire K p q I) := by
  classical
  let B : Box.Blocks {p,q} (fun _ : I => Box.unit P) (wire K p q I).toBox := {
    ne := by simp
    on := Format.On.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _)
    emb i := Box.Emb.point (i,i)
    disjoint := by
      intro _ _ _ _ x hx h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h.1 rfl
      · exact h.2 rfl
  }
  refine IsStack.mk B ?_ ?_
  · intro i _
    rw [wire_val]
    change (if i = i then (1:K) else 0) = 1
    rw [_root_.ite_eq_left rfl]
  rintro ⟨i,j⟩ h
  rw [wire_val] at h
  by_cases e : i = j
  · subst j; exact ⟨i,(),rfl⟩
  · exact (h (_root_.ite_eq_right e)).elim

end Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
