module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Incidence
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Connecting maps through bridges

We state local versions too (arbitrary index set at each row) since e.g.
a vertical sequence may only be short exact almost everywhere.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter Function DC
open scoped ENNReal

variable {Ω : Type} {E : Ω → Point} {s : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}} {u : Ultrafilter Ω}
  (T : Transfer E u s κ) {I : Ω → Type}
  {X Y Z : ∀ n, I n → DC (E n).R}


namespace Bridge

variable {T} {A B C : DC T.target.R} (p : T.Bridge A X) (q : T.Bridge B Y) (r : T.Bridge C Z)

lemma rep_d (x : A) :
    ∀ᶠ ω in T.env, ∀ i, p.rep (A.d x) ω i = (X _ i).d (p.rep x ω i) := by
  unfold rep
  rw [← Hom.d_f]
  exact T.rep_dc_d X _

lemma rep_p (x : A) (k) :
    ∀ᶠ ω in T.env, ∀ i, p.rep (A.p k x) ω i = (X _ i).p k (p.rep x ω i) := by
  unfold rep
  rw [← Hom.p_f]
  exact T.rep_dc_p X _ _

lemma rep_homog {x : A} {k} (h : A.p k x = x) :
    ∀ᶠ ω in T.env, ∀ i, (X _ i).p k (p.rep x ω i) = p.rep x ω i := by
  filter_upwards [p.rep_p x k] with ω e i
  rw [← e,h]

universe v
variable (J : ∀ n, I n → Sort v) {f : A ⟶d B} {g : B ⟶d C}
    (f' : ∀ n i, J n i → X n i ⟶d Y n i)
    (g' : ∀ n i, J n i → Y n i ⟶d Z n i)

lemma repH_δ_local (h : Short f g)
    (hf : ∀ x, ∀ᶠ ω in T.env, ∀ i j, q.rep (f.f x) ω i = (f' _ i j).f (p.rep x ω i))
    (hg : ∀ x, ∀ᶠ ω in T.env, ∀ i j, r.rep (g.f x) ω i = (g' _ i j).f (q.rep x ω i))
    (k l : ℤ) (e : k+1 = l) (z : C.H k) :
    ∀ᶠ ω in T.env, ∀ i j (h' : Short (f' (T.idx ω) i j) (g' _ i j)),
      p.repH l (h.δ k l e z) ω i = h'.δ k l e (r.repH k z ω i) := by
  obtain ⟨x,y,hx,hy,a,rfl⟩ := h.exists_pair k l e z
  have dx : A.d x = 0 := h.cycle hx (by rw [a,dd])
  have dy : C.d (g.f y) = 0 := by rw [g.d_f, ← a, h.zero hx]
  filter_upwards [p.rep_homog hx, q.rep_homog hy, p.repH_cls l dx, r.repH_cls k dy,
    hf x, hg y, q.rep_d y] with ω hx' hy' dx' dy' hf hg d i j h'
  rw [h.δ_cls k l e hx hy a, dx', dy', hg i j]
  exact (h'.δ_cls k l e (hx' i) (hy' i) (by rw [← hf, a, d])).symm

variable {p q r}
lemma Zoom.repH_δ {f' : ∀ n i, X n i ⟶d Y n i} {g' : ∀ n i, Y n i ⟶d Z n i}
    (hf : p.Zoom q f f') (hg : q.Zoom r g g') (h : Short f g)
    (k l : ℤ) (e : k+1 = l) (z : C.H k) :
    ∀ᶠ ω in T.env, ∀ i (h' : Short (f' (T.idx ω) i) (g' _ i)),
      p.repH l (h.δ k l e z) ω i = h'.δ k l e (r.repH k z ω i) := by
  simpa using repH_δ_local p q r (fun _ _ => Unit) (fun n i _ => f' n i) (fun n i _ => g' n i)
    h (fun x => by simpa using hf x) (fun x => by simpa using hg x) k l e z

end Bridge
end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}

open DC

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

variable {a : HD I K} {a' : RowSeq I (Paint K)}

lemma repH_cut_δ (hc : Cart c c') (hd : Draw d d') (ha : Draw a a')
    (h : (T.fleet F).Monic c a)
    (j k : ℤ) (e : j+1 = k) (z : ((T.fleet F).slot (insert a c) d).H j) :
    ∀ᶠ ω in T.env, ∀ i (h' : (F (T.idx ω) i).Monic (c' _ i) (a' _ i)),
      (T.slotChart F hc (hd.sub ha)).repH k ((h.short d).δ j k e z) ω i =
        (h'.short (d' _ i)).δ j k e
          ((T.slotChart F (hc.insert ha h.nonneg) hd).repH j z ω i) := by
  refine (Bridge.repH_δ_local (T.slotChart F hc (hd.sub ha)) (T.slotChart F hc hd)
    (T.slotChart F (hc.insert ha h.nonneg) hd)
    (fun n i => (F n i).Monic (c' n i) (a' n i))
    (fun n i m => (F n i).up _ (sub_le_self _ m.nonneg))
    (fun n i _ => (F n i).cut _ _ _) (h.short d) ?_ ?_ j k e z).mono
      fun _ f i m => f i m (m.short _)
  · intro x
    exact (T.rep_up F hc (hd.sub ha) hd (sub_le_self _ h.nonneg) x).mono
      fun _ f i m => f i (sub_le_self _ m.nonneg)
  · intro x
    exact (rep_to hc (hc.insert ha h.nonneg) hd hd
      ((T.fleet F).to_res (Set.subset_insert _ _) _) x).mono
        fun _ f i _ => f i ((F _ _).to_res (Set.subset_insert _ _) _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
