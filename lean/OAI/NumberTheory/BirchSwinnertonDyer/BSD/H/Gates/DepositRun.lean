module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Deposit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Tile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob.SelectorRun

@[expose] public section
noncomputable section

/-!
# Buying a hoard of deposits

Patch common splits of all slots. For each patch leaf and each tile
(output bin path), on every triple compute residual using selectors,
then bin the output with the comb.

Constantly many clock ticks (hence polynomial cost).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

open Filter

variable (k : Knob) {W : Type} [CommRing W] [Shop W] {M : Clock W} {d : ℕ}

private lemma residual_run {x : Triple W} {B : Triple ℝ}
    (bx : ∀ i, M.Fits d (x i) (B i)) (hh : 1 / M d ≤ k.h) :
    M.Run d (d+17) (fun u =>
      ∃ z, M.Fits (d+17) z (∏ i, B i) ∧
        ∀ t ∈ u, ∀ I, Thin k.h I → ∀ᶠ c in cues,
          listen I (t z) = listen I (k.residual I c (fun i => t (x i)))) := by
  have arm (i : Slot) := k.run (d := d+1)
    ((one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))).trans hh)
    ((bx i).mono (by omega)) ((bx (i+1)).mul (bx (i+2)) (by omega))
  have card (e) : Fintype.card Slot ≤ M e :=
    le_trans (by norm_num [Slot]) (M.huge _)
  refine (Clock.Run.many arm (by omega) (by omega) (card d)).bind ?_
  intro u hu
  choose v ev y f c using hu
  have wy (i) : M.Fits (d+15) (y i) (∏ i, B i) := by rw [prod_slot i]; exact f i
  have wx : M.Fits (d+16) (∏ i, x i) (∏ i, B i) := by
    rw [prod_slot 0 x,prod_slot 0 B]
    exact ((bx _).mono (show d ≤ d+1 by omega)).mul
      ((bx _).mul (bx _) (by omega)) (by omega)
  refine .pure (by omega)
    ⟨_,wx.sub (.total wy (by omega) (card _)) (by omega),fun t ht I hi => ?_⟩
  filter_upwards [eventually_all.mpr fun i => c i t (ev i ht.1) I hi] with p sel
  rw [k.residual_eval]
  simp only [map_sub,map_prod,map_sum,sel,map_mul]

private lemma fill_run {x : Triple W} {B : Triple ℝ}
    {T} (C : Comb T) (p : Patch k.h T) (j : C.deck)
    (bx : ∀ i, M.Fits d (x i) (B i)) (hh : 1 / M d ≤ k.h)
    (hc : C.grid.n ≤ M d) :
    M.Run d (d+23) (fun u =>
      ∃ z, M.Fits (d+23) z (∏ i, B i) ∧
        ∀ t ∈ u, C.Filled k p j (fun i => t (x i)) (t z)) := by
  refine (residual_run k bx hh).bind ?_
  rintro u ⟨z,f,r⟩
  have run := C.grid.run p.line C.axes j f (hc.trans (M.mono (by omega)))
  rw [C.length] at run
  refine run.map ?_
  rintro v ⟨y,g,s⟩
  refine ⟨y,g,fun t ht I hi => ?_⟩
  filter_upwards [r t ht.1 I hi, cues_small (s t ht.2 I)] with c e b
  rw [C.tile_eval,b,e]
  rfl

private lemma comb (M : Clock W) (d : ℕ) :
    ∃ C : Comb (M d), C.deck.card ≤ M (d+2) ∧ C.grid.n ≤ M (d+1) := by
  classical
  obtain ⟨grid,num,fine⟩ := Mesh.fine (Span.bound_full (M d) (M.nn d))
  let C : Comb (M d) := {
    pos := M.pos d
    grid := grid
    fine := fine
    axes := Finset.univ.toList
    mem := by simp
    length := by simp [Auxiliary,Slot]}
  refine ⟨C,?_, ?_⟩
  · rw [Comb.deck,Mesh.card_deck,C.length]
    exact (pow_le_pow_left₀ (by positivity) num _).trans
      (M.step (by omega) (by decide))
  · change (grid.n : ℝ) ≤ _
    linarith

variable {α : Type} [Fintype α]

private lemma card_triple (M : Clock W) {e}
    (hc : Fintype.card α ≤ M d) (de : d < e) :
    Fintype.card (Triple α) ≤ M e := by
  have h : (Fintype.card α : ℝ)^3 ≤ M e :=
    (pow_le_pow_left₀ (by positivity) hc _).trans (M.step de (by decide))
  simpa [Triple,Slot] using h

open Fan

theorem run_deposits {x : α → W} {B : α → ℝ}
    (hh : 1 / M d ≤ k.h) (hc : Fintype.card α ≤ M d)
    (bx : ∀ a, M.Fits d (x a) (B a)) :
    M.Run d (d+153) (fun u =>
      ∃ H : Hoard α W, H.deck.card ≤ M (d+153) ∧
        (∀ j q, M.Fits (d+153) (H.out j q) (∏ i, B (q i))) ∧
        ∀ t ∈ u, H.Valid k x t) := by
  have f : Fit M B d (Scene.mk Set.univ (fun _ => x)) := ⟨hc,fun _ => bx⟩
  refine Clock.Run.bind (f.patch hh) ?_
  rintro u ⟨D,s,cd,sc,h⟩
  choose p hp using fun i => (h i).2
  obtain ⟨C,cc,cn⟩ := comb M (d+125)
  have d127 : D.card ≤ M (d+127) :=
    cd.trans ((div_le_self (M.nn _) (M.one d)).trans (M.mono (by omega)))
  have d128 : Fintype.card (D × C.deck) ≤ M (d+128) := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul d127 cc C.deck.card_nn (M.nn _)).trans (M.step_mul (by omega))
  have d129 : Fintype.card ((D × C.deck) × Triple α) ≤ M (d+129) := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul d128 (card_triple M hc (show d < d+128 by omega))
      (Nat.cast_nonneg _) (M.nn _)).trans (M.step_mul (by omega))
  have run (z : (D × C.deck) × Triple α) :=
    fill_run (d := d+130) k C (p z.1.1) z.1.2
      (fun i => ((h z.1.1).1.fits i (z.2 i)).mono (by omega))
      ((one_div_le_one_div_of_le (M.pos d) (M.mono (by omega))).trans hh)
      (cn.trans (M.mono (by omega)))
  refine Clock.Run.before ?_ (show d+125 ≤ d+129 by omega)
  refine (Clock.Run.many run (by omega) (by omega) d129).map ?_
  intro v hv
  choose w ew y by' fill using hv
  let out (d : D × C.deck) (q : Triple α) := y (d,q)
  exact ⟨⟨.of (D × C.deck), (fun d : D × C.deck => C.frac (p d.1) d.2), out⟩,
    d128.trans (M.mono (by omega)),fun i q => by' (i,q),
    fun t ht => C.assemble k p out sc hp ht.1
      (fun i q => fill (i,q) t (ew (i,q) ht.2))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
