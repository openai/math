module

public import OAI.NumberTheory.Langlands.AG.Higher.Run

/-!
# Fundamental families

For each subset of vertices we specify a subcomplex of singular
chains. When monotone and solid on each nonempty face (`Royal`),
fundamental chain families (`Banner`) exist with any anchor in
degree -1. Any two with the same anchor are homotopic (respecting
the face supports). In particular evaluating at the top yields
the same result modulo boundaries and proper faces. `Tint` is the
result-testing setup we use; compare two explicit single-simplex
banners, or else one with a constructed banner projected from a
second royal family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

namespace Run
open simplex

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type}

abbrev Menu (X : Space k) (ι : Type) := Set ι → Listello X

/-- Monotone; solid on every nonempty set of vertices. -/
structure Royal (A : Menu X ι) : Prop where
  mono : Monotone A
  solid {s} : s.Nonempty → Solid (A s)

variable {A : Menu X ι} {B : Menu Y ι}
    {M : Type*} [AddCommGroup M] [Module ℚ M]

abbrev Ports (ι : Type) (n : ℕ) := Fin n → ι

def faces {n} (r : Ports ι n → M) (e : Ports ι (n+1)) :=
  alt fun i => r (e ∘ i.succAbove)

lemma faces_faces {n} (r : Ports ι n → M) (e : Ports ι (n+2)) : faces (faces r) e = 0 :=
  alt_alt _ fun i j => by rw [Function.comp_assoc, skip_swap]; rfl

structure Banner (A : Menu X ι) where
  val (n : ℕ) (e : Ports ι n) : Comb X n
  mem {n} (e : Ports ι n) : val n e ∈ hall (A (Set.range e)) n
  eqn {n} (e : Ports ι (n+1)) : diff (val _ e) = faces (val n) e

namespace Royal
variable (h : Royal A) {n m : ℕ}
include h

lemma faces_mem {r : Ports ι n → Comb X m}
    (H : ∀ e, r e ∈ hall (A (Set.range e)) m)
    (e) : faces r e ∈ hall (A (Set.range e)) m :=
  alt_mem fun _ => hall_mono (h.mono (Set.range_comp_subset_range _ _) _) (H _)

lemma raise {a : Comb X 0} (ha : a ∈ hall (A ∅) 0) :
    ∃ b : Banner A, ∀ e, b.val 0 e = a := by
  let R n := {r : Ports ι n → Comb X n //
    (∀ e, r e ∈ hall (A (Set.range e)) n) ∧ ∀ e, Round (faces r e)}
  let u : R 0 := ⟨fun _ => a,fun _ => hall_mono (h.mono (Set.empty_subset _) _) ha,
    fun _ => trivial⟩
  have step (n) (r : R n) : ∃ s : R (n+1), ∀ e, diff (s.val e) = faces r.val e := by
    choose v hv p using fun e => (h.solid (Set.range_nonempty e)).bound
      (h.faces_mem r.prop.1 e) (r.prop.2 e)
    refine ⟨⟨v,hv,fun e => ?_⟩,p⟩
    rw [Round,faces,alt_map]
    simp only [p]
    exact faces_faces r.val e
  choose f hf using step
  let g := Nat.rec (motive:=R) u f
  exact ⟨⟨fun n => (g n).val,fun {n} => (g n).prop.1,
    fun {n} => hf n (g n)⟩, fun _ => rfl⟩

variable (x y : Banner A) (hy : ∀ e, x.val 0 e = y.val 0 e)

private def Tune (x y : Banner A) (c : Ports ι n → Comb X (n+1)) : Prop :=
  (∀ e, c e ∈ hall (A (Set.range e)) (n+1)) ∧
  ∀ e, diff (x.val (n+1) e - y.val (n+1) e - faces c e) = 0

private lemma fill {c : Ports ι n → Comb X (n+1)} (t : Tune x y c)
    (e : Ports ι (n+1)) :
    ∃ w ∈ hall (A (Set.range e)) (n+2),
      diff w = x.val _ e - y.val _ e - faces c e :=
  (h.solid (Set.range_nonempty e)).bound
    (Submodule.sub_mem _ (Submodule.sub_mem _ (x.mem _) (y.mem _)) (h.faces_mem t.1 e))
    (t.2 e)

include hy

private lemma tune (n) : ∃ c, Tune (n:=n) x y c := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun e => ?_⟩
    simp [x.eqn,y.eqn,faces,hy,alt]
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    choose v hv p using h.fill x y hc
    refine ⟨v,hv,fun e => ?_⟩
    rw [map_sub,map_sub,faces,alt_map,x.eqn,y.eqn]
    simp only [p,alt_sub]
    rw [show alt (fun i : Fin (n+2) => faces c (e ∘ i.succAbove)) = 0 from faces_faces c e,sub_zero]; exact sub_self _

/-- Coincidence modulo any submodule absorbing facets and boundaries. -/
lemma compare (e : Ports ι (n+1)) (f : Comb X (n+1) →ₗ[ℚ] M) {S : Submodule ℚ M}
    (facet : ∀ i : Fin (n+1), ∀ q ∈ A (Set.range (e ∘ i.succAbove)) (n+1), f (here q) ∈ S)
    (boundary : ∀ q ∈ A (Set.range e) (n+2), f (diff (here q)) ∈ S) :
    f (x.val _ e) - f (y.val _ e) ∈ S := by
  obtain ⟨c,hc⟩ := h.tune x y hy n
  obtain ⟨w,hw,p⟩ := h.fill x y hc e
  rw [← map_sub,← sub_add_cancel (x.val _ e - _) (faces c e), ← p, map_add]
  refine S.add_mem (here_mem (f.comp diff) hw boundary) ?_
  rw [faces,alt_map]
  exact alt_mem fun i => here_mem f (hc.1 _) (facet i)

end Royal

def shine (g : X ⟶ Y) {n} : Comb X n →ₗ[ℚ] Comb Y n :=
  ext (fun x => here (x ≫ g))

lemma shine_here (g : X ⟶ Y) {n} (x : Sig X n) :
    shine g (here x) = here (x ≫ g) := ext_here _ _

lemma diff_shine (g : X ⟶ Y) {n} (z : Comb X (n+1)) :
    diff (shine g z) = shine g (diff z) :=
  here_eq (diff.comp _) ((shine g).comp diff) (P:=⊤) (by simp [hall_all])
    fun _ _ => by simp [diff_here,shine_here,alt_map]

def Banner.map (b : Banner A) (g : X ⟶ Y)
    (h : ∀ s n, ∀ x ∈ A s n, (x ≫ g) ∈ B s n) : Banner B where
  val _ e := shine g (b.val _ e)
  mem e := here_mem _ (b.mem e) (fun x hx => by rw [shine_here]; exact at_hall (h _ _ x hx))
  eqn e := by rw [diff_shine,b.eqn,faces,alt_map]; rfl

section
variable {t : ℕ} {D : Menu X (Fin (t+1))}

def Flag (D : Menu X (Fin (t+1))) (f : Sig X (t+1)) : Prop :=
  ∀ ⦃n⦄ (e : Ports (Fin (t+1)) n), (arrow e ≫ f) ∈ D (Set.range e) n

def Flag.banner {f : Sig X (t+1)} (h : Flag D f) : Banner D where
  val _ e := here (arrow e ≫ f)
  mem e := at_hall (h e)
  eqn e := by simp [diff_here,faces,← Category.assoc,facet,simplex.comp]

lemma Flag.root {f} (h : Flag D f) : h.banner.val _ id = here f := by
  simp [banner,id_arrow]

structure Tint (D : Menu X (Fin (t+1))) (S : Submodule ℚ M)
    (l : Sig X (t+1) → M) : Prop where
  facet : ∀ s i, i ∉ s → ∀ q ∈ D s (t+1), l q ∈ S
  boundary : ∀ q ∈ D Set.univ (t+2), alt (fun j => l (simplex.facet j ≫ q)) ∈ S

namespace Tint
variable {S : Submodule ℚ M} {l : Sig X (t+1) → M}
    (w : Tint D S l) (r : Royal D)
    {x : Sig X (t+1)} (h : Flag D x)
include w r h

lemma delta (b : Banner D)
    (e : ∀ i, h.banner.val 0 i = b.val 0 i) :
    l x - ext l (b.val _ id) ∈ S := by
  rw [← ext_here l x, ← h.root]
  apply r.compare _ _ e
  · intro i q hq; rw [ext_here]
    exact w.facet _ i (by simp) q hq
  · rw [Set.range_id]
    simpa [diff_here,alt_map,ext_here] using w.boundary

variable [Subsingleton (Sig X 0)]

lemma match_flags {y} (p : Flag D y) : l x - l y ∈ S := by
  rw [← ext_here l y, ← p.root]
  exact w.delta r h _ fun _ => congrArg here (Subsingleton.elim ..)

lemma null_of {C : Menu Y (Fin (t+1))} (hc : Royal C)
    (a : (C ∅ 0).Nonempty)
    (g : Y ⟶ X) (gC : ∀ s n, ∀ y ∈ C s n, (y ≫ g) ∈ D s n)
    (m : ∀ y ∈ C Set.univ (t+1), l (y ≫ g) ∈ S) :
    l x ∈ S := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨b,hb⟩ := hc.raise (at_hall hu)
  have hw := w.delta r h (b.map g gC) fun i => by
    change _ = shine g (b.val 0 i)
    rw [hb,shine_here]
    exact congrArg here (Subsingleton.elim ..)
  have t := b.mem id
  rw [Set.range_id] at t
  have hv : ext l (shine g (b.val _ id)) ∈ S := here_mem ((ext l).comp (shine g)) t (by simpa [shine_here,ext_here] using m)
  exact (S.sub_mem_iff_left hv).mp hw

end Tint
end
