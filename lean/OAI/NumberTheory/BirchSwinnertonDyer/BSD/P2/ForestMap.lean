module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Move

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped List

/-! ## Syntax for transporting forests -/

variable {I J K A B D : Type*}

/-- A label map respects marks and edges. -/
structure ForestMap (MI : I → A → Prop) (EI : I → I → A → Prop)
    (MJ : J → B → Prop) (EJ : J → J → B → Prop)
    (e : I ↪ J) (f : A → B) : Prop where
  mark {i a} : MI i a → MJ (e i) (f a)
  edge {i j a} : EI i j a → EJ (e i) (e j) (f a)

variable {MI : I → A → Prop} {EI : I → I → A → Prop}
variable {MJ : J → B → Prop} {EJ : J → J → B → Prop}
variable {MK : K → D → Prop} {EK : K → K → D → Prop}
variable {e : I ↪ J} {f : A → B}
variable {ps qs : List A} {vs : List I}

namespace ForestMap

theorem refl (M : I → A → Prop) (E : I → I → A → Prop) :
    ForestMap M E M E (.refl I) id where
  mark h := h
  edge h := h

theorem trans {e' : J ↪ K} {g : B → D}
    (h : ForestMap MI EI MJ EJ e f) (k : ForestMap MJ EJ MK EK e' g) :
    ForestMap MI EI MK EK (e.trans e') (g ∘ f) where
  mark m := k.mark (h.mark m)
  edge m := k.edge (h.edge m)

theorem mono {M : I → A → Prop} {E : I → I → A → Prop} (m : MI ≤ M) (n : EI ≤ E) :
    ForestMap MI EI M E (.refl I) id where
  mark := m _ _
  edge := n _ _ _

end ForestMap


theorem ArrowOK.map {r : I → ℕ} {i : I} {a : A} (h : ArrowOK MI EI r i a)
    (t : ForestMap MI EI MJ EJ e f) (s : J → ℕ) (hs : ∀ i, s (e i) = r i) :
    ArrowOK MJ EJ s (e i) (f a) := by
  cases h with
  | mark m => exact .mark (t.mark m)
  | edge j lt g => exact .edge (e j) (by rwa [hs,hs]) (t.edge g)

theorem Oriented.map {r : I → ℕ} (h : Oriented MI EI r ps vs)
    (t : ForestMap MI EI MJ EJ e f) (s : J → ℕ) (hs : ∀ i, s (e i) = r i) :
    Oriented MJ EJ s (ps.map f) (vs.map e) :=
  ⟨h.nodup.map e.injective, by simpa using h.rel.imp (fun _ _ a => a.map t s hs)⟩

theorem Rooted.map (h : Rooted MI EI ps vs) (t : ForestMap MI EI MJ EJ e f) :
    Rooted MJ EJ (ps.map f) (vs.map e) := by
  obtain ⟨r,h⟩ := h
  exact (h.map t (Function.extend e r 0) (fun _ => Function.Injective.extend_apply e.injective ..)).rooted

theorem Forest.map (h : Forest MI EI ps) (t : ForestMap MI EI MJ EJ e f) :
    Forest MJ EJ (ps.map f) := by
  obtain ⟨_,h⟩ := h
  exact (h.map t).forest

variable {M : I → A → Prop} {E : I → I → A → Prop}

theorem Rooted.mono (h : Rooted MI EI ps vs) (m : MI ≤ M) (n : EI ≤ E) :
    Rooted M E ps vs := by simpa [show (Function.Embedding.refl I : I → I) = id from rfl] using h.map (.mono m n)


theorem Forest.mono (h : Forest MI EI ps) (m : MI ≤ M) (n : EI ≤ E) :
    Forest M E ps := by simpa using h.map (.mono m n)

variable {e₁ : I ↪ K} {e₂ : J ↪ K} {f₁ : A → D} {f₂ : B → D}
variable {zs : List B} {ws : List J}

theorem Rooted.join (h : Rooted MI EI ps vs) (k : Rooted MJ EJ zs ws)
    (t : ForestMap MI EI MK EK e₁ f₁) (u : ForestMap MJ EJ MK EK e₂ f₂)
    (d : Disjoint (Set.range e₁) (Set.range e₂)) :
    Rooted MK EK (ps.map f₁ ++ zs.map f₂) (vs.map e₁ ++ ws.map e₂) := by
  obtain ⟨r,h⟩ := h
  obtain ⟨s,k⟩ := k
  let q := Function.extend e₁ r (Function.extend e₂ s 0)
  have hq₁ i : q (e₁ i) = r i := e₁.injective.extend_apply ..
  have hq₂ i : q (e₂ i) = s i := by
    have n : ¬ ∃ j, e₁ j = e₂ i := Set.disjoint_right.mp d ⟨i,rfl⟩
    unfold q
    rw [Function.extend_apply', e₂.injective.extend_apply]
    exact n
  exact ((h.map t q hq₁).append (k.map u q hq₂) fun i hi hi' =>
    Set.disjoint_left.mp d (List.mem_map.mp hi |>.imp fun _ => And.right)
      (List.mem_map.mp hi' |>.imp fun _ => And.right)).rooted


theorem Forest.join (h : Forest MI EI ps) (k : Forest MJ EJ zs)
    (t : ForestMap MI EI MK EK e₁ f₁) (u : ForestMap MJ EJ MK EK e₂ f₂)
    (d : Disjoint (Set.range e₁) (Set.range e₂)) :
    Forest MK EK (ps.map f₁ ++ zs.map f₂) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.join k t u d).forest

theorem Rooted.nil : Rooted M E [] [] := ⟨0,.nil⟩

theorem Forest.nil : Forest M E [] := Rooted.nil.forest

variable {i j : I} {a : A}

theorem Rooted.mark (h : M i a) : Rooted M E [a] [i] :=
  ⟨0,.cons (.mark h) (by simp) .nil⟩

theorem Forest.mark (h : M i a) : Forest M E [a] := (Rooted.mark h).forest

theorem Rooted.edge (h : i ≠ j) (g : E i j a) : Rooted M E [a] [i] := by
  classical
  exact ⟨fun x => if x = j then 0 else 1, .cons (.edge j (by simp [h]) g) (by simp) .nil⟩

theorem Forest.edge (h : i ≠ j) (g : E i j a) : Forest M E [a] := (Rooted.edge h g).forest

theorem Rooted.cons_mark (h : Rooted M E ps vs) (m : M i a) (n : i ∉ vs) :
    Rooted M E (a::ps) (i::vs) :=
  h.imp fun _ => Oriented.cons (.mark m) n


theorem Rooted.perm (h : Rooted M E ps vs) (p : ps ~ qs) :
    ∃ ws, vs ~ ws ∧ Rooted M E qs ws := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,vw,k⟩ := h.perm p
  exact ⟨_,vw,k.rooted⟩

theorem Rooted.subperm (h : Rooted M E ps vs) (p : qs <+~ ps) :
    ∃ ws, ws <+~ vs ∧ Rooted M E qs ws := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,vw,k⟩ := h.subperm p
  exact ⟨_,vw,k.rooted⟩

theorem Forest.perm (h : Forest M E ps) (p : ps ~ qs) : Forest M E qs :=
  h.subperm p.symm.subperm

theorem Rooted.marks (p : I → A) (n : vs.Nodup) (h : ∀ i ∈ vs, M i (p i)) :
    Rooted M E (vs.map p) vs :=
  ⟨0,n,by simpa using fun i hi => ArrowOK.mark (E:=E) (rank:=0) (h i hi)⟩

theorem Forest.marks (p : I → A) (n : vs.Nodup) (h : ∀ i ∈ vs, M i (p i)) :
    Forest M E (vs.map p) :=
  (Rooted.marks p n h).forest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
