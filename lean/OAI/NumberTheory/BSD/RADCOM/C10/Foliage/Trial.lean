module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Pass
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Post-exit trial cut, center exit space X, others B, spectator Y.
C lives in B*X, targets V in B*Y. -/
def Sheet.Ob.exitTrial {S : Sheet} [S.Length] [S.Complete] [S.Tensor] [S.Rectangle]
    {ι : Type} (X B Y : S.Ob) (C : S.Cut) (Z : ι → S.Ob) (q : ι → S.Arr) (V : ι → S.Cut) :=
  meets ((B.id * X.swap Y).map (C * Y.full)) fun i =>
    (B.id * Y.id * q i).comap (V i * (Z i).full)

variable {W : Coh} [W.Core] {ι : Type} [Fintype ι]

lemma Coh.len_exitTrial {X B Y : W.N.Ob} {C} (c : C ≤ (B*X).full)
    {Z : ι → W.N.Ob} {q : ι → W.N.Arr} (hq : ∀ i, q i :ₒ X ⟶ Z i)
    {V : ι → W.N.Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    len (X.exitTrial B Y C Z q V) =
      len ((W.νη.ob X).exitTrial (W.νη.ob B) (W.νη.ob Y) (W.νη.cut C)
        (W.νη.ob ∘ Z) (W.νη.arr ∘ q) (W.νη.cut ∘ V)) := by
  have l : (B.id * X.swap Y).map (C * Y.full) ≤ (B*Y*X).full := by
    simpa [mul_assoc] using (B.id * X.swap Y).map_le_full (C * Y.full)
  rw [Ob.exitTrial, ← W.νη.len_cut (W.νη.dom_all _) ((meets_le_self ..).trans l),
    map_meets_finite W.νη.cut, W.νη.cut_mapT, W.νη.cut_mul, W.νη.cut_fullT, W.νη.arr_mulT,
    W.νη.arr_idT, W.νη.arr_swapT, Ob.exitTrial]
  · congr 2
    funext i
    rw [W.νη.cut_comapT, W.νη.cut_mul, W.νη.cut_fullT, W.νη.arr_mulT, W.νη.arr_mulT,
      W.νη.arr_idT, W.νη.arr_idT]
    · rfl
    · rw [Arr.tgt_mul, Arr.tgt_mul, Ob.tgt_id, Ob.tgt_id, (hq i).tgt]
      exact Cut.mul_le_full (v i) le_rfl
  · rw [Arr.src_mul, Ob.src_id, Ob.src_swap, ← mul_assoc]
    exact Cut.mul_le_full c le_rfl
  · intro i z hz
    apply W.νη.cut_infT (hz.trans l)
    simpa [(hq i).src] using (B.id * Y.id * q i).comap_le_full (V i * (Z i).full)

namespace C09.Weaver.Cloth
variable {G : QGroup} {L : Weaver W G} [L.Ready] {I : Type} [Finite I]
variable (c : L.Cloth I)

variable {d w : ℝ} {P : I → Profile G} {E : Edges I (Profile G)}
local notation "T" => (L.tape d w)

/-- Augmented section before exit. -/
def expanded (d w) (E : Edges I (Profile G)) (P : I → Profile G) :=
  c.incident (L.tape d w) P ⊓ (W.η.ob (L.tape d w).obj).full * c.sec E

variable [L.Masked] {l r : ι → ℝ}

lemma expanded_mask (hp : ∀ i, (P i).Lsc)
    (hd : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
    {Y} (n : W.Neutral Y) {V : ι → W.G.Cut} (v : ∀ i : ι, W.Clear (c.obj * Y) (V i)) :
    ((W.D (c.obj * Y)).restrict (· ≤ c.fieldCut E P * (W.η.ob Y).full)).P (fees l r V) w =
      len (meets (c.expanded d w E P * (W.η.ob Y).full) fun i =>
        (W.η.ob (T).obj).cross (c.baseOb * W.η.ob Y) (L.mask d w (l i) (r i)) (V i)) := by
  rw [fieldCut, Cut.inf_mul_cut (c.sec_le _) (c.kernels_le _) le_rfl,
    ← L.pressure d w c hp n ((c.clear_sec E).mul n.clear_full) hd v]
  have ub : c.incident T P ≤ (W.η.ob (T).obj * c.baseOb).full := by
    rw [Ob.full_mul]; exact c.incident_le ..
  rw [expanded, Cut.inf_mul_cut ub (Cut.mul_le_full le_rfl (c.sec_le _)) le_rfl, mul_assoc,
    trialCut]
  simp only [Coh.cyl, W.η.ob_mulT]

/-- Exited mask identity, with X center exit space, B old board, Y spectator.
All slot and exit data explicit. -/
lemma expanded_pressure (hp : ∀ i, (P i).Lsc)
    (hd : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
    {X B Y : W.N.Ob} (a : X.Apart B)
    {f g} (hf : f :ₒ W.η.ob (T).obj ⟶ W.νη.ob X)
    (hg : W.Integral c.obj B.widen g)
    (es : g.dropLen (c.sec E) = 0)
    (eu : (f * g).dropLen (c.expanded d w E P) = 0)
    {C} (hc : C ≤ (B*X).full) (ec : W.νη.cut C = (f*g).map (c.expanded d w E P))
    {Z : ι → W.N.Ob} {q : ι → W.N.Arr} (hq : ∀ i, q i :ₒ X ⟶ Z i)
    (mask : ∀ i, (W.νη.arr (q i) ⊚ f).ker = L.mask d w (l i) (r i))
    {V : ι → W.N.Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    ((W.D (B*Y).widen).restrict (· ≤ g.map (c.fieldCut E P) * (W.νη.ob Y).full)).P
      (fees l r (W.νη.cut ∘ V)) w = len (X.exitTrial B Y C Z q V) := by
  let k := g * (W.νη.ob Y).id
  have n := W.neutral_widen Y
  have i : W.Integral (c.obj * Y.widen) (B*Y).widen k := by
    rw [Ob.widen_mul]
    exact hg.mul (W.integral_id n.bundle)
  have s : c.sec E ≤ g.src.full := by rw [hg.on.src]; exact c.sec_le E
  have e : k.dropLen (c.sec E * (W.νη.ob Y).full) = 0 := by
    unfold k
    rw [Arr.dropLen_mul_id s, es, zero_mul]
  have u : c.fieldCut E P ≤ c.sec E := inf_le_left
  have j (m) := (W.clear_νη (v m)).comap i (c.neutral.mul n)
  have ub : c.expanded d w E P ≤ (W.η.ob (T).obj * c.baseOb).full :=
    inf_le_right.trans (Cut.mul_le_full le_rfl (c.sec_le E))
  have v' (m) : W.νη.cut (V m) ≤ (W.νη.ob B * W.νη.ob Y).full := by
    rw [← W.νη.ob_mulT]
    exact W.νη.cut_le_fullT (v m)
  rw [← Arr.map_mul_id (u.trans s) le_rfl]
  refine (i.P_exit (W.neutral_widen _) ((c.clear_sec E).mul n.clear_full) e
      (mul_le_mul' u le_rfl) _ _).trans ?_
  have t : g :ₒ c.baseOb ⟶ W.νη.ob B := hg.on
  rw [Coh.len_exitTrial hc hq v, ec, Ob.exitTrial]
  dsimp only [Function.comp_def]
  rw [Arr.len_after hf t ub eu
      (W.νη.apart_obT a) (fun m => W.νη.arr_on (hq m)) v']
  simp only [mask]
  exact c.expanded_mask hp hd n j

end C09.Weaver.Cloth
end OAI.NumberTheory.BSD.RADCOM
