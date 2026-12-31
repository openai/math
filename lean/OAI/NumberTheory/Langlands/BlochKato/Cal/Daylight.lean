module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Score.Played
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Score.Pearl
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Unwarped
public import OAI.NumberTheory.Langlands.BlochKato.Cal.LongMotion
public import OAI.NumberTheory.Langlands.BlochKato.Cal.LongPlane.LongPlaneAPI

/-!
# In daylight
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ} {Ω : Type} {p : Run Ω}
    {R J : Type} {N : R → ℕ} [∀ a, NeZero (N a)]
    {s : Score g D (Tag.shape (J := J) N)}
    {m n : Type} [Fintype m] [Fintype n]
variable {X : ℕ → Type} [∀ k, MeasurableSpace (X k)]
    {e : Look g X} {v : ∀ i, X (p.k i)}

abbrev noon (p : Run Ω) (e : Look g X) := sun p e (fun _ => 2)

lemma Spotlit.reads (l : Spotlit p e v) :
    Reads (noon p e v) (sun p e (fun _ => 1) v) (fun i => e (p.k i)) v where
  toScene := by simpa using! l.scene 1 zero_lt_one
  atOne := by
    filter_upwards [p.tendsto.eventually l.looks] with i h
    obtain ⟨_,_,_,t⟩ := h
    exact fun x y => (t.sun_eq zero_lt_one _ x y).trans (one_mul _)

namespace Score.Played
variable [Finite R] [Finite J] (H : s.Played r)

/-- Pulling tape along run. -/
abbrev spool (p : Run Ω) := fun i => H.tape (p.k i)

lemma weighsAt (l : Spotlit p e v) :
    WeighsAt p.f r (H.spool p) (fun i => e (p.k i)) v :=
  fun {_} _ _ S P Q {_ _} ha ht =>
    l.δ_limit (H.trim S (fun _ => P)).lit (H.trim S (fun _ => Q)).lit ha ht (H.metric S P Q)

lemma wings (l : Spotlit p e v) :
    Wings p.U p.span (H.spool p) (fun i => e (p.k i)) v := by
  unfold spool
  constructor
  · exact p.grows_long
  · intro _ _ _ S
    exact (H.longHeat S 1).comp p.tendsto
  · intro _ _ _ _ _ _ S A P Q x y
    obtain ⟨P,a,rfl⟩ := x.unwind
    obtain ⟨Q,b,rfl⟩ := y.unwind
    exact (H.far_square S A (Q := P) (P := Q) a b).comp p.tendsto
  · intro _ _ _ S P Q x y
    obtain ⟨P,_,rfl⟩ := x.unwind
    obtain ⟨Q,_,rfl⟩ := y.unwind
    exact l.solar (x := fun k => H.tape k S (P k))
      (y := fun k => H.tape k S (Q k)) (H.trim S P).lit (H.trim S Q).lit

lemma rings [LongPlane] [DecidableEq m] [DecidableEq n]
    {S : Stack (Marker.shape (J := J) N) m}
    {T : Stack (Marker.shape (J := J) N) n}
    (l : Spotlit p e v) {Y A}
    (h : s.cloth.Touched s.pearl (noon p e v) (toLong p) S T Y A)
    (t : s.cloth.Etches s.pearl p T)
    {M} (d : Tendsto A p.f (𝓝 M)) :
    RingsAt p.f r (H.spool p) (fun i => e (p.k i)) v S T Y M := by
  obtain ⟨_,_,_,_,_,u⟩ := H.toTuned.law.reach H.toTuned.glazed l.reads h d t
  exact LongPlane.rings (fun _ => (H.tune.physical _).hasRate)
    ((p.tendsto.eventually l.looks).mono fun _ ⟨_,_,_,f⟩ => ⟨_,f.toLaw,f.prism⟩)
    (H.weighs.comp p.tendsto) (H.wings l) u

end Score.Played

end OAI.NumberTheory.Langlands.BlochKato.Cal
