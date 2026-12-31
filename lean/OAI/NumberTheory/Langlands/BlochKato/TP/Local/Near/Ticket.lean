module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Audience

/-!
# Single ticket volume bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function Tower
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
local notation:max "Σ₀" M:arg => LiftChain.cycles M 0
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable {m : ℕ} {a b : ℝ} {I J : Gap p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

def flash (x C d r m I) :=
  (aria g x C d r).quot.f m ∘ₗ solo (g.clock m) x C d (Cell.zone I).ind

lemma flash_zero (x C d r m I z) :
    flash g x C d r m I z = 0 ↔ solo (g.clock m) x C d I.zone.ind z ∈
    LinearMap.range (solo (g.clock m) x C d r) :=
  Hom.quot_exact ..

def peek (x C d) (ha : 0 ≤ a) (I : Gap p) :=
  lit (g.clock 1) x (C := insert (τ x a) C) (d := d)
    ((F 1).seen_of_mem _ ha (Set.mem_insert ..)) I.zone.ind

private lemma inj {C'} (sub : C ⊆ C') (e : C = C') :
    Injective ((F 1).res sub d).f := by
  subst C'
  have h x : ((F 1).res sub d).f x = x := ((F 1).to_res sub d).map_self x
  intro x y e
  rwa [h,h] at e


namespace Forum
variable (w : Forum S)
include w

lemma small (hc : Stem x T C) (f : Float S T d) (rf : Light.Fast r t)
    (ha : 0 ≤ a) (q : ∀ v ∈ I.zone, a ≤ v.h * tv (Light.red r v)) :
    m * S.E.rk (peek g x C d ha I) ≤ S.E.rk (flash g x C d r m I) := by
  have scale := Hom.rk_unary (aria g x C d r) (aria g x C d I.zone.ind)
    (w.song g hc f rf.ne).flat (w.song_fin g hc rf 1)
    (IsIdempotentElem.map I.zone.ind_mul_self _) ((Commute.all ..).map _) m
  change S.E.rk (flash ..) = m * S.E.rk (flash g x C d r 1 I) at scale
  rw [scale]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have W := w.weave (p:=p) 1
  let π := Γ ((F 1).capEval [τ x] C d _ ha)
  refine (S.E.rk_comp_surjective _ π ((hc.clean W f).eval (hc.reg W) ha)).ge.trans ?_
  refine S.E.rk_le_ker_target ?_ (w.song_fin g hc rf 1)
  intro z hz
  obtain ⟨u,eu⟩ := (flash_zero ..).mp hz
  let s := (hc.front (p:=p) W).seen (d := d)
  erw [LinearMap.comp_apply]
  suffices π (solo (g.clock 1) x C d I.zone.ind z) = 0 from
    (lamp_eval _ x s ha _ z).symm.trans this
  have eq : solo (g.clock 1) x C d I.zone.ind z =
      solo (g.clock 1) x C d (I.zone.ind * r) u := by
    rw [map_mul, Module.End.mul_apply, eu, ← Module.End.mul_apply, ← map_mul,
      Sector.ind_mul_self]
  rw [eq]
  apply Subtype.ext
  have zero := w.shield g s rf.ne ha q u
  have h := (F 1).capEval_res [τ x] (Set.subset_insert (τ x a) C) d a ha (lamp (g.clock 1) x s (I.zone.ind*r) u)
  rw [zero, map_zero] at h
  exact inj _ (by simp [panes]) (h.symm.trans (map_zero _).symm)

omit w in
private lemma peek_eq (ha : 0 ≤ a) {D} {e} (le : d ≤ e)
    (j : (F 1).To (insert (τ x a) C) d (insert (τ x a) D) e) (iso : Bijective (Γ j.map)) :
    S.E.rk (peek g x C d ha I) = S.E.rk (peek g x D e ha I) :=
  (S.E.rk_eq_square _ _ (LinearMap.ext fun v =>
    (lit_link (g.clock 1) x ((F 1).seen_of_mem _ ha (by simp))
      ((F 1).seen_of_mem _ ha (by simp)) le j I.zone.ind v).symm) iso.2 iso.1).symm

private lemma peek_nudge (ha : 0 ≤ a) {e} (n : Nudge y d e)
    (co : (F 1).CoTimer (τ x) (τ y) C) :
    S.E.rk (peek g x C d ha I) = S.E.rk (peek g x C e ha I) := by
  obtain ⟨_,_,guard⟩ := co a ha
  exact peek_eq _ _ n.le ((F 1).to_up _ n.le) (cycles_bij _ ((w.weave _).nudge n _ guard) 0)


private lemma peek_low (f : Float S {x,y} d) (sk : Skirts {x} d)
    (h : Leaf {x} y c t) (q : Pay (F 1) (τ x) (τ y) c)
    (tr : Trim S y d t) (ha : 0 ≤ a) :
    S.E.rk (peek g x {c} d ha I) = S.E.rk (peek g x ∅ tr.low ha I) := by
  rw [w.peek_nudge g ha tr.left q.co, ← w.peek_nudge g ha tr.right q.co]
  symm
  have sub : insert (τ x a) ∅ ⊆ ({τ x a,c} : Set (Paint K)) := by simp
  exact peek_eq g ha le_rfl ((F 1).to_res sub _)
    ((w.weave 1).activate h ((Stem.nil x).full_timer ha)
      (tr.float h.fee_nn f.flip sk) tr.fee sub (by simpa using Set.pair_comm _ _))

lemma peek_replace (ne : x ≠ y) (f : Float S {x,y} d) (sk : Skirts {x} d)
    (h : Leaf {x} y c (b * Real.log p)) (q : Pay (F 1) (τ x) (τ y) c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (lp : 0 < Real.log p) :
    S.E.rk (peek g x {c} d ha I) = headcount g x y d ha hb I (Cell.full lp) := by
  obtain ⟨tr⟩ := trim S y d (b*Real.log p)
  rw [w.peek_low g f sk h q tr,
    ← w.peek_low g f sk (.second ne hb) (((w.weave 1).twin ne).pay hb) tr]
  simp [headcount,Duo.mask]
  rfl


lemma lower (ne : x ≠ y) (f : Float S {x,y} d) (sk : Skirts {x} d)
    (h : Leaf {x} y c (b * Real.log p)) (q : Pay (F 1) (τ x) (τ y) c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (lp : 0 < Real.log p) (rf : Light.Fast r t)
    (rate : ∀ v ∈ I.zone, a ≤ v.h * tv (Light.red r v)) :
    m * headcount g x y d ha hb I (Cell.full lp) ≤ S.E.rk (flash g x {c} d r m I) := by
  rw [← w.peek_replace g ne f sk h q]
  exact w.small g (Stem.leaf_one h) f rf ha rate

end Forum

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
