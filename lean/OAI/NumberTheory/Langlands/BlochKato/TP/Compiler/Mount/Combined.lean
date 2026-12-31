module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Anchorage
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.GridMesh
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Assembly

/-!
# Mounting the pre-Join stencils and marker actors on a joined grid
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

open Script Spec

open scoped IsMulCommutative in
lemma combine_rings {ι R A H : Type} [CommRing R] [CommRing A] [Ring H]
    (u : Subring H) (y : R →+* H) (m : ι → A →+* H)
    (hy : ∀ x, y x ∈ u) (hm : ∀ i x, m i x ∈ u)
    (hym : ∀ x i a, Commute (y x) (m i a))
    (hmm : ∀ i j, i ≠ j → ∀ a b, Commute (m i a) (m j b)) :
    ∃ (S : Type) (_ : CommRing S) (f : S →+* H) (yy : R →+* S) (mm : ι → A →+* S),
      (∀ x, f x ∈ u) ∧ (∀ x, f (yy x) = y x) ∧ ∀ i a, f (mm i a) = m i a := by
  let L : Set H := Set.range y ∪ {z | ∃ i a, m i a = z}
  let S := Subring.closure L
  have : IsMulCommutative S := by
    apply Subring.isMulCommutative_closure
    rintro _ (⟨x,rfl⟩|⟨i,a,rfl⟩) _ (⟨x',rfl⟩|⟨j,b,rfl⟩) _ <;> unfold Commute SemiconjBy
    · rw [← map_mul, ← map_mul, mul_comm]
    · exact hym x j b
    · exact (hym x' i a).symm
    · by_cases h : i = j
      · rw [h, ← map_mul, ← map_mul, mul_comm]
      · exact hmm i j h a b
  have h : S ≤ u := by
    apply Subring.closure_le.mpr
    rintro _ (⟨x,rfl⟩|⟨i,a,rfl⟩)
    · exact hy x
    · exact hm i a
  exact ⟨S, inferInstance, S.subtype,
    y.codRestrict S (fun x => Subring.subset_closure (Or.inl ⟨x,rfl⟩)),
    fun i => (m i).codRestrict S (fun a => Subring.subset_closure (Or.inr ⟨i,a,rfl⟩)),
    fun x => h x.2, fun _ => rfl, fun _ _ => rfl⟩

variable {n : ℕ} {P : Type}
  [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {C : Ac.{0}} [Abel C] [Measured C] {g : Grid C (Stack n P)}
  (length : ∀ d, len C (g.obj d) = volume d)
  (meet : ∀ d e, g.wire (d ⊓ e) = g.wire d ⊓ g.wire e)

include length meet in
lemma separate (b c : Box (Axes n)) (i : Axes n) (h : (b i).1 + (c i).2 ≤ 0) :
    g.wire (slot P b) ⊓ g.wire (slot P c) = ⊥ := by
  rw [← meet, ← slot_inf]
  have hz : aid (g.obj (slot P (b ⊓ c))) = 0 := by
    apply len_faithful C
    rw [length, slot_volume]
    apply Paving.vol_zero i
    exact (add_le_add inf_le_left inf_le_right).trans h
  apply le_bot_iff.mp
  rintro _ ⟨x,rfl⟩
  rw [AddSubgroup.mem_bot, ← Mor.aid_apply x, hz, Mor.zero_apply, map_zero]

variable [IsOrderedAddMonoid P]

include length meet in
public theorem combined [NeZero n]
    {Good : (A : Type) → [Ring A] → Prop}
    (good : ∀ X : C, 0 < len C X → Good (Mor X X))
    {T : Type} {p : Plan n T} {B : T → Box (Axes n)} {E : Set (Word T)}
    (hp : p.Valid B) {D : ℝ} (hD : 1 ≤ D) {N : ℕ} (hN : 0 < N)
    {CY : Ac.{0}} [Abel CY] {Y : Grid CY (Fin n → P)}
    {pin : Pin →+ P} (hpin : ∀ h, pin (h • Pin.H) = Poles.box (h,0))
    (pre : Pre p B E pin Y N D)
    (word : Y.Actor →+* g.Actor)
    (hw : ∀ (x : Y.Actor) d, x.Shifts d → (word x).Shifts (d,0))
    {CM : Ac.{0}} [Abel CM] {A : Twist.Anch}
    {M : Grid CM (Twist.Context A (Fin n))}
    (a : Twist.Actors M) (mark : Fin n → a.R →+* g.Actor)
    (hm : ∀ i x d, Twist.Shift (a.act x) d → (mark i x).Shifts (peg pin i d))
    (hwm : ∀ (x : Y.Actor) d, x.Shifts d → ∀ i z, Commute (word x) (mark i z))
    (hmm : ∀ i j, i ≠ j → ∀ x y, Commute (mark i x) (mark j y)) :
    ∃ (S : Type) (_ : CommRing S)
      (shift : S → Box (Axes n) → Prop) (s : T → Stencil (Axes n) S),
      p.layout.Stage shift s B E N D ∧ Mesh Good shift N := by
  obtain ⟨R,_,y,s,hy,ha,hym,hscalar⟩ := pre
  obtain ⟨S,_,f,φ,μ,hb,hφ,hμ⟩ := combine_rings g.bounded (word.comp y) mark
    (fun x => by
      obtain ⟨d,hd⟩ := hy x
      exact ⟨_,hw _ _ hd⟩)
    (fun i z => by
      obtain ⟨d,hd⟩ := a.bounded z
      exact ⟨_,hm i _ _ hd⟩)
    (fun x => by
      obtain ⟨d,hd⟩ := hy x
      exact hwm _ _ hd)
    hmm
  have push {x d} (hx : (y x).Shifts d) : (f (φ x)).Shifts (d,0) := by
    rw [hφ]; exact hw _ _ hx
  have pushMoves {x d} (hx : Moves y x d) : Moves f (φ x) (d,0) := by
    obtain ⟨hx,v,hv,hs⟩ := hx
    refine ⟨push hx, φ v, by rw [← map_mul, hv, map_one], ?_⟩
    simpa using push hs
  choose mv hmv hinv hink using fun i =>
    marker_anchors f pin hpin i a (μ i)
      (fun x d hx => by rw [hμ]; exact hm _ _ _ hx)
      (fun x r => φ (s ((p.contact i).scalar x r)).total)
      (fun x hx hn r hr => pushMoves (hscalar i x hx hn r hr))
  obtain ⟨s',hs⟩ := Plan.assembly hp hD hN ha (micShift_laws (slot_mono P) f)
    φ (fun _ _ hx => push hx) mv (fun i j r => (hmv i j r).1) hinv hink
  refine ⟨S, inferInstance, _, s', hs, ?_⟩
  refine mesh_grid (slot_mono P) (separate length meet) f hN
    (fun b => (length _).trans (slot_volume P b)) good ?_ ?_
  · intro x
    obtain ⟨d,hd⟩ := hb x
    obtain ⟨b,hb⟩ := slot_cofinal P d
    exact ⟨b,hd.mono hb⟩
  intro k r
  have : ∃ x, Moves f x (slot P (point (Pi.single k r))) := by
    rcases k with i|⟨i,j⟩
    · rw [slot_main]
      obtain ⟨x,hx⟩ := hym i (Poles.box (r,-r)) (by simp)
      exact ⟨_,pushMoves hx⟩
    · exact ⟨_,hmv i j r⟩
  obtain ⟨x,hx,v,hv,hs⟩ := this
  exact ⟨x,v,hv,hx,by rwa [micShift, map_neg]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
