module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon

/-!
# Lift globe action through a Binding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {P : Packets K} (L : D.Binding P) {G : ℕ → Globe}
  {U V W : Coef}

structure Meridian (g : D.Gnomon G) where
  run (i : ℕ) (U : Coef) : (G i).S →+* Module.End D.E.R (L.M U)
  pays (i U s p) (h : (G i).pays s p) {d} (hd : P.Null d) :
    L.X U d ≤ (L.X U (d + mark i (Pole.pin K p))).comap (run i U s)
  natural (i) {U V : Coef} (s) (f : U →+ V) :
    (L.map f).comp (run i U s) = (run i V s).comp (L.map f)
  comm (i j : ℕ) (hid : i ≠ j) (U s t) : Commute (run i U s) (run j U t)
  ink (i U s) {d x} (hx : x ∈ D.X U d) : run i U s (L.ink U x) = L.ink U (g.run i U s x)

def Charge (f : D.M U →ₗ[D.E.R] D.M V) (k : ℕ →₀ Pole K) : Prop :=
  ∀ {d x}, x ∈ D.X U d → f x ∈ D.X V (d+k)

structure Paired (f : D.M U →ₗ[D.E.R] D.M V) (F : L.M U →ₗ[D.E.R] L.M V)
    (k : ℕ →₀ Pole K) : Prop where
  left : Charge f k
  right {d x} : P.Null d → x ∈ L.X U d → F x ∈ L.X V (d + rect k)
  ink {d x} : x ∈ D.X U d → F (L.ink U x) = L.ink V (f x)

structure Portable : Prop where
  natural : L.Natural
  ink_add {U : Coef} {d x y} (hx : x ∈ D.X U d) (hy : y ∈ D.X U d) :
    L.ink U (x + y) = L.ink U x + L.ink U y
  mono (U : Coef) : Monotone (D.X U)
  mono' (U : Coef) {d e} : P.Null d → P.Null e → d ≤ e → L.X U d ≤ L.X U e
  bind {U V : Coef} (f : D.M U →ₗ[D.E.R] D.M V) (k) : Charge f k → ∃! F, L.Paired f F k

variable {L} {f f' : D.M U →ₗ[D.E.R] D.M V} {F F' : L.M U →ₗ[D.E.R] L.M V} {k k' : ℕ →₀ Pole K}

namespace Paired

lemma one : L.Paired (U := U) .id .id 0 where
  left := fun hx => by simpa
  right _ hx := by simpa
  ink _ := rfl

lemma map (H : L.Portable) (a : U →+ V) : L.Paired (D.map a) (L.map a) 0 where
  left := fun {d _} hx => by rw [add_zero]; exact D.goes a d hx
  right hd hx := by rw [map_zero, add_zero]; exact L.goes a _ hd hx
  ink hx := (H.natural a hx).symm

lemma comp {g : D.M V →ₗ[D.E.R] D.M W} {A : L.M V →ₗ[D.E.R] L.M W}
    (h : L.Paired g A k') (e : L.Paired f F k) : L.Paired (g.comp f) (A.comp F) (k+k') where
  left := fun hx => by rw [← add_assoc]; exact h.left (e.left hx)
  right hd hx := by
    rw [_root_.map_add, ← add_assoc]
    exact h.right (hd.add (P.null_rect _)) (e.right hd hx)
  ink hx := by rw [LinearMap.comp_apply, e.ink hx, h.ink (e.left hx)]; rfl

lemma mono (H : L.Portable) (h : L.Paired f F k) (le : k ≤ k') : L.Paired f F k' where
  left := fun hx => H.mono V (by gcongr) (h.left hx)
  right hd hx := H.mono' V (hd.add (P.null_rect k)) (hd.add (P.null_rect k'))
    (by gcongr; exact rect_le_rect.mpr le) (h.right hd hx)
  ink hx := h.ink hx

lemma unique (H : L.Portable) (h : L.Paired f F k) (h' : L.Paired f F' k') : F = F' :=
  let u := h.mono H (show k ≤ k ⊔ k' from le_sup_left)
  (H.bind _ _ u.left).unique u (h'.mono H le_sup_right)

lemma add (H : L.Portable) (h : L.Paired f F k) (h' : L.Paired f' F' k) :
    L.Paired (f+f') (F+F') k where
  left := fun hx => (D.X V _).add_mem (h.left hx) (h'.left hx)
  right hd hx := (L.X V _).add_mem (h.right hd hx) (h'.right hd hx)
  ink hx := by rw [LinearMap.add_apply, h.ink hx, h'.ink hx,
    ← H.ink_add (h.left hx) (h'.left hx)]; rfl

lemma changeFee (H : L.Portable) (h : L.Paired f F k) (fee : Charge f k') : L.Paired f F k' := by
  obtain ⟨G, hg⟩ := (H.bind _ _ fee).exists
  exact (h.unique H hg).symm ▸ hg

lemma eq (H : L.Portable) (h : L.Paired f F k) (h' : L.Paired f' F' k')
    (e : f = f') : F = F' :=
  unique (k' := k') H h (e.symm ▸ h')

end Paired

lemma Portable.meridian (H : L.Portable) (g : D.Gnomon G) : Nonempty (L.Meridian g) := by
  have fee (i U s p) (h : (G i).pays s p) :
      Charge (g.run i U s) (Finsupp.single i (Pole.pin K p)) :=
    fun hx => g.pays i U s p h _ hx
  have bound i U s : ∃ F k, L.Paired (g.run i U s) F k := by
    obtain ⟨p, hp⟩ := (G i).exists_pays s
    obtain ⟨F, hF⟩ := (H.bind _ _ (fee i U s _ hp)).exists
    exact ⟨F, _, hF⟩
  choose F k h using bound
  have add i U s t : F i U (s+t) = F i U s + F i U t :=
    (h _ _ _).eq H
      (Paired.add H ((h i U s).mono H le_sup_left) ((h i U t).mono H le_sup_right))
      (_root_.map_add _ s t)
  let run i U : (G i).S →+* Module.End D.E.R (L.M U) :=
    { toFun := F i U
      map_add' := add i U
      map_mul' := fun s t => (h _ _ _).eq H ((h _ _ _).comp (h _ _ _)) (map_mul _ s t)
      map_one' := (h _ _ _).eq H Paired.one (map_one _)
      map_zero' := by simpa using add i U 0 0 }
  exact ⟨{
    run := run
    pays := fun i U s p hp _ hd _ hx =>
      ((h i U s).changeFee H (fee _ _ _ _ hp)).right hd hx
    natural := fun i _ _ s f =>
      ((Paired.map H f).comp (h _ _ _)).eq H ((h _ _ _).comp (Paired.map H f)) (g.natural i s f)
    comm := fun i j ne U s t =>
      ((h i U s).comp (h j U t)).eq H ((h j U t).comp (h i U s)) (g.comm i j ne U s t)
    ink := fun i U s _ _ hx => (h i U s).ink hx }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding
