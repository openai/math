module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Cable

/-!
# Wide sections in principal parts

We use two places (∞ and some finite), alternately enlarging twists to
allow poles. A wide section permits both poles. Map to principal parts
by reading the ∞ component ("tag"); this agrees with minus the sum of
the other components. All combinatorics of the two widths is here.
No finiteness assumptions on any modules.

Design: all that matters are two types of largeness:
* `cover` through opposite poles: P spanned by wide tags and tails;
* `peel`: a wide section whose tag is a sum of tails can be written
  as a sum of two sections (each type of pole separately),
  controlling the finite caps of the first section (`unpack`).
We can shrink which tails considered in peel, enlarge in cover.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped Classical

variable {R V : Type} [Ring R]

structure Wharf (P : Ob R) (V : Type) where
  G : Ob R
  C : V → Ob R
  load (v : V) : G →ₗ[R] C v
  ins (v : V) : C v →ₗ[R] P

namespace Wharf

variable {P Q : Ob R} (W : Wharf P V) (U : Wharf Q V)

def tag (v:V) : W.G →ₗ[R] P := W.ins v ∘ₗ W.load v

def room (v:V) : Submodule R P := LinearMap.range (W.ins v)

lemma ins_mem (v x) : W.ins v x ∈ W.room v := ⟨x,rfl⟩

lemma tag_mem (v x) : W.tag v x ∈ W.room v := W.ins_mem ..

/-- Send Γ, tails, principal parts; coherence only here at v. -/
structure Flight (f : W.G →ₗ[R] U.G) (d : P →ₗ[R] Q) (v : V)
    (c : W.C v →ₗ[R] U.C v) : Prop where
  load x : U.load v (f x) = c (W.load v x)

  ins y : U.ins v (c y) = d (W.ins v y)

section
variable {W U} {f : W.G →ₗ[R] U.G} {d : P →ₗ[R] Q} {v c} (h : W.Flight U f d v c)
include h

lemma Flight.tag (x) : U.tag v (f x) = d (W.tag v x) := by
  change U.ins v _ = _
  rw [h.load,h.ins]
  rfl

lemma Flight.room : W.room v ≤ (U.room v).comap d := by
  rintro _ ⟨x,rfl⟩
  rw [Submodule.mem_comap, ←h.ins]
  exact U.ins_mem ..

lemma Flight.comp {Z : Ob R} {X : Wharf Z V} {g e b}
    (k : U.Flight X g e v b) :
    W.Flight X (g ∘ₗ f) (e ∘ₗ d) v (b ∘ₗ c) where
  load x := by rw [LinearMap.comp_apply,k.load,h.load,LinearMap.comp_apply]
  ins y := by rw [LinearMap.comp_apply,k.ins,h.ins,LinearMap.comp_apply]

lemma Flight.then {X : Wharf Q V} {g b}
    (k : U.Flight X g LinearMap.id v b) : W.Flight X (g ∘ₗ f) d v (b ∘ₗ c) :=
  h.comp k

end

section
variable {W} {X : Wharf P V} {f v c} (h : W.Flight X f LinearMap.id v c)
include h

lemma Flight.le_room : W.room v ≤ X.room v := h.room

lemma Flight.room_le (s : Surjective c) : X.room v ≤ W.room v := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := s x
  rw [h.ins, LinearMap.id_apply]
  exact W.ins_mem ..

end


variable [Fintype V]

structure Runs : Prop where
  sep (x y : W.G) : (∀ v, W.load v x = W.load v y) → x=y
  balance (x) : ∑ v, W.tag v x = 0
  exact (z : ∀ v, W.C v) : (∑ v, W.ins v (z v)) = 0 → ∃ x, ∀ v, W.load v x = z v

def Rich : Prop := ∀ x : P, ∃ z : ∀ v, W.C v, ∑ v, W.ins v (z v) = x

section
variable {W} (h : W.Runs)
include h

lemma Runs.misc (v x) :
    ∑ i ∈ Finset.univ.erase v, W.tag i x = -W.tag v x :=
  eq_neg_of_add_eq_zero_right <| by
    rw [Finset.add_sum_erase _ (fun i => W.tag i x) (Finset.mem_univ v), h.balance]

/-- The tag of a hot section, in terms of any bounds at finite places. -/
lemma Runs.pile (v x) {m : V → Submodule R P}
    (hx : ∀ i, i ≠ v → W.tag i x ∈ m i) :
    W.tag v x ∈ FIN.pile m := by
  apply neg_mem_iff.mp
  rw [←h.misc]
  exact Submodule.sum_mem _ (fun i hi => single_pile _ i (hx i (Finset.ne_of_mem_erase hi)))

lemma Runs.pile_of (v) {m : V → Submodule R P}
    (low : ∀ i, i ≠ v → W.room i ≤ m i) (x) :
    W.tag v x ∈ FIN.pile m :=
  h.pile v x (fun i hi => low i hi (W.tag_mem ..))

end


variable (H S : Wharf P V)

/-- H and S respectively hot and stake. We use only local invariance
(raising widths away from the place doesn't change its cap). -/
structure Pair (v : V) (h : H.G →ₗ[R] W.G) (s : S.G →ₗ[R] W.G) : Prop where
  w : W.Runs
  hot : H.Runs
  stake : S.Runs
  warm (i) : ∃ c, H.Flight W h LinearMap.id i c ∧ (i = v → Surjective c)
  wet (i) : ∃ c, S.Flight W s LinearMap.id i c ∧ (i ≠ v → Surjective c)

namespace Pair
variable {W H S} {v h s} (p : W.Pair H S v h s)
include p

lemma cover (hr : H.Rich) (sr : S.Rich) {m : V → Submodule R P}
    (hot : ∀ i, i ≠ v → H.room i ≤ m i)
    (stake : S.room v ≤ m v) (x : P) :
    ∃ z, x - W.tag v z ∈ pile m := by
  choose a g _ using p.warm
  choose b k _ using p.wet
  obtain ⟨u,hu⟩ := hr x
  obtain ⟨t,ht⟩ := sr x
  let y := fun i => a i (u i) - b i (t i)
  have val i : W.ins i (y i) = H.ins i (u i) - S.ins i (t i) := by
    rw [map_sub,(g i).ins,(k i).ins]
    rfl
  obtain ⟨z,hz⟩ := p.w.exact y (by simp only [val, Finset.sum_sub_distrib, hu, ht, sub_self])
  use z
  change x - W.ins v _ ∈ _

  rw [hz,val, ←hu, ←Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← sub_add,add_sub_cancel_right]
  exact add_mem
    (Submodule.sum_mem _ (fun i hi =>
      single_pile _ i (hot i (Finset.ne_of_mem_erase hi) (H.ins_mem ..))))
    (single_pile _ v (stake (S.ins_mem ..)))

lemma unpack (x : W.G) (u : ∀ i, H.C i) (t : S.C v)
    (hu : W.tag v x = S.ins v t + ∑ i ∈ Finset.univ.erase v, H.ins i (u i)) :
    ∃ y z, h y + s z = x ∧ ∀ i, i ≠ v → H.load i y = -u i := by
  choose a g ga using p.warm
  choose b k kb using p.wet
  obtain ⟨o,ho⟩ := ga v rfl (W.load v x - b v t)
  let f : ∀ i, H.C i := update (fun i => -u i) v o
  have eq : H.ins v (f v) = ∑ i ∈ Finset.univ.erase v, H.ins i (u i) := by
    calc
      _ = W.ins v (a v (f v)) := ((g v).ins _).symm
      _ = W.tag v x - S.ins v t := by
        dsimp [f]
        rw [update_self,ho,map_sub,(k v).ins]
        rfl
      _ = _ := by rw [hu,add_sub_cancel_left]
  obtain ⟨y,hy⟩ := p.hot.exact f (by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ v),eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, Finset.ne_of_mem_erase hi])

  have surj i : ∃ z, b i z = W.load i (x-h y) := by
    by_cases i = v
    · subst i
      refine ⟨t,?_⟩
      rw [map_sub,(g v).load,hy]
      simp [f,ho]
    exact kb i ‹_› _
  choose l hl using surj
  obtain ⟨z,hz⟩ := p.stake.exact l (by
    convert p.w.balance (x-h y) using 1
    apply Finset.sum_congr rfl
    intro i _
    exact ((k i).ins _).symm.trans (congrArg _ (hl i)))
  have e : s z = x - h y := p.w.sep _ _ (by intro i; rw [(k i).load,hz,hl])
  exact ⟨y,z,by rw [e,add_sub_cancel],fun i hi => by simp [hy,f,hi]⟩

lemma peel (x : W.G) (m : V → Submodule R P) (l : ∀ i, Submodule R (H.C i))
    (hot : ∀ i, i ≠ v → m i ≤ (l i).map (H.ins i))
    (stake : m v ≤ S.room v) (hx : W.tag v x ∈ pile m) :
    ∃ y z, h y + s z = x ∧ ∀ i, i ≠ v → H.load i y ∈ l i := by
  obtain ⟨f,hf,he⟩ := hx
  have this (i) : ∃ u ∈ l i, i ≠ v → H.ins i u = f i := by
    by_cases d : i ≠ v
    · obtain ⟨u,c,e⟩ := hot i d (hf i)
      exact ⟨u,c,fun _ => e⟩
    · exact ⟨0,(l i).zero_mem,fun q => (d q).elim⟩
  choose u mu eu using this
  obtain ⟨t,et⟩ := stake (hf v)

  obtain ⟨y,z,e,k⟩ := p.unpack x u t (by
    rw [←he,et, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    congr 1
    exact (Finset.sum_congr rfl fun i hi => eu i (Finset.ne_of_mem_erase hi)).symm)
  exact ⟨y,z,e,fun i hi => k i hi ▸ neg_mem (mu i)⟩

lemma peel' (x : W.G) (m : V → Submodule R P)
    (hot : ∀ i, i ≠ v → m i ≤ H.room i)
    (stake : m v ≤ S.room v) (hx : W.tag v x ∈ pile m) :
    ∃ y z, h y + s z = x := by
  obtain ⟨y,z,e,_⟩ := p.peel x m (fun _ => ⊤)
    (fun i hi => by rw [Submodule.map_top]; exact hot i hi) stake hx
  exact ⟨y,z,e⟩

end Pair
end Wharf

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
