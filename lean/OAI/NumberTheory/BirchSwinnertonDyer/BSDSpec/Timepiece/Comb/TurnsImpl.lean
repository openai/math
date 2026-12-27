module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {p : Nat.Primes}

section

variable {J : Type} [Fintype J] (g : Geometry J X)

private lemma power_gain
    {P M L : LM J (End X)} {v : Series J X} {x : Fin (p : ℕ) → Series J X} {t b d : ℝ}
    (fP : g.Raises P total 0)
    (fM : g.Raises M total (-b))
    (depth : ∀ i, g.Depth (x i) (t + (i.val : ℝ) * b))
    (sum : P.act v = ∑ i, (M ^ i.val * P).act (x i))
    (pr : L * P = L)
    (faster : g.Raises (L * M) total (-d)) :
    g.Depth (L.act v - L.act (x 0)) (t + (b - d)) := by
  rw [show L.act v = L.act (P.act v) by rw [← LM.act_mul, pr], sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), map_add, Fin.val_zero, pow_zero, one_mul,
    ← LM.act_mul, pr, add_sub_cancel_right, map_sum]
  refine g.depth_sum (fun i hi => ?_)
  have : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero this
  rw [hn, pow_succ', mul_assoc, LM.act_mul, LM.act_mul, ← LM.act_mul]
  have r := faster.depth ((fM.pow n).depth (fP.depth (depth i)))
  rw [hn, show t + ((n.succ : ℕ) : ℝ) * b + 0 + (n : ℝ) * -b + -d = t + (b - d) by
    push_cast; ring] at r
  exact r

end

variable [Length.Complete C] {G : Grid (End X)} {B : ℝ}

namespace Paint
variable {J : Type} [Fintype J] (F : G.Frame J) (e : Bool ↪ J) {r : ℝ}
  {U : Slot (F.along e) r} {D : Paint p U}

/-- Unique filtered expansion, including spectators.
Slot element v is given in its default representative. -/
lemma Primitive.expand (h : D.Primitive len B) (hs : D.Strong len B)
    (leaf : Bool) (a : ℝ) (v : Series J X) (hv : (onAxes e U.rep).act v = v) :
    let w := r / (p : ℝ)
    let S := onAxes e ((F.along e).strip leaf a (a + w))
    let M := onAxes e D.mask
    let P := onAxes e U.rep
    let good := fun x : Fin (p : ℕ) → Series J X =>
      (∀ i, S.act (x i) = x i) ∧ v = ∑ i, (M ^ i.val * P).act (x i)
    ∃ x, good x ∧ (∀ t, F.geo.Depth v t ↔
      ∀ i, F.geo.Depth (x i) (t + (i.val : ℝ) * (B * w))) ∧ (∀ y, good y → y = x) := by
  intro w S M P good
  obtain ⟨c, supp, pack, extract, recombine, fast⟩ := (h.2 hs).2 leaf a
  let R := fun i => onAxes e (c i)
  let x := fun i => (R i).act v
  have support (i) : S.act (x i) = x i := by
    have eq : S * R i * P = R i := by unfold S R P; rw [← map_mul, ← map_mul, pack]
    dsimp only [x]
    rw [show S.act ((R i).act v) = S.act ((R i).act (P.act v)) by rw [hv]]
    rw [← LM.act_mul, ← LM.act_mul, eq]
  have sum : v = ∑ i, (M ^ i.val * P).act (x i) := by
    conv_lhs => rw [← hv, ← recombine, map_sum, LM.act_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, LM.act_mul, map_mul, LM.act_mul]
    rw [support, map_mul, map_pow]
  refine ⟨x, ⟨support, sum⟩, fun t => ⟨?_, ?_⟩, ?_⟩
  · intro ht i
    have a : F.geo.Raises (R i) total (-(-((i.val : ℝ) * B * w))) :=
      (F.loss_onAxes_iff e (supp i)).mp (fast i)
    rw [← mul_assoc, ← neg_neg ((i.val : ℝ) * B * w)]
    exact a.depth ht
  · intro ht
    have fp : F.geo.Raises P total (-0) :=
      (F.loss_onAxes_iff e U.rep_supported).mp U.rep_filtered
    have fm : F.geo.Raises M total (-(B * w)) := (F.loss_onAxes_iff e D.mask_supported).mp h.1
    rw [sum]
    refine F.geo.depth_sum (fun i _ => ?_)
    rw [LM.act_mul]
    have := (fm.pow i.val).depth (fp.depth (ht i))
    rwa [neg_zero, add_zero, mul_neg, add_neg_cancel_right] at this
  · rintro y ⟨s, h⟩
    funext i
    change _ = (R i).act v
    rw [h, map_sum]
    have e' (k : Fin (p : ℕ)) : (R i).act ((M ^ k.val * P).act (y k)) =
        if i = k then y k else 0 := by
      conv_lhs => rw [← s k, ← LM.act_mul, ← LM.act_mul]
      unfold R M P
      rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, mul_assoc, extract]
      split
      · exact s k
      · rw [map_zero, LM.act_zero]
    simp_rw [e']
    simp

end Paint

namespace Weft

variable {I : Type} {W : Weft G}

private lemma path_gain {t h : ℝ} (hh : 0 < h)
    (ex : Excellent len p W (phase p h))
    (f : Fin ((p : ℕ) + 1) ↪ I) (F : G.Frame I) (e : Tri ↪ I) (K : Colors p W F B)
    (hs : (K.paint (xz.trans e) ((p : ℝ) * h)).Strong len B)
    (v : Series Tri X) :
    let T := F.along e
    let U (i : Bool ↪ Tri) := W.slot (T.along i)
    let L := path (U xy h) (U yz h)
    let Q := onAxes xz (U xz h).rep
    T.geo.Depth v t → Q.act v = 0 →
      T.geo.Depth (L.act v) (t + (B * h - B * (h / (p : ℝ)))) := by
  intro T U L Q hv kernel
  let r := (p : ℝ) * h
  let m (i : Bool ↪ Tri) (s : ℝ) := (K.paint (i.trans e) s).mask
  let P := onAxes xz (U xz r).rep
  let M := onAxes xz (m xz r)

  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hr : h + h ≤ r := by unfold r; nlinarith
  have hh' : h ≤ r := by linarith
  have norm : r / (p : ℝ) = h := by unfold r; field_simp
  have fP : T.geo.Raises P total 0 := by
    simpa only [neg_zero] using
      (T.loss_onAxes_iff xz (U xz r).rep_supported).mp (U xz r).rep_filtered

  -- Expand the width-(p·h) endpoint class.
  have prim := ex f F B K (xz.trans e) r (hh.trans_le hh') (phase_prime_mul _ hh)
  obtain ⟨x, ⟨sx, sum⟩, dx, _⟩ :=
    prim.expand T xz (U := U xz r) hs false 0 (P.act v) (by
      rw [← LM.act_mul]; dsimp [P]; rw [← map_mul, Slot.rep_mul])
  have d := (dx t).mp (by simpa only [add_zero] using fP.depth hv)
  rw [norm] at d sx
  have fM : T.geo.Raises M total (-(B * h)) := by
    simpa only [norm] using
      (T.loss_onAxes_iff xz (K.paint (xz.trans e) r).mask_supported).mp prim.1

  have cheap (i : Bool ↪ Tri) :
      T.geo.Raises (onAxes i (m i h)) total (-(B * (h / (p : ℝ)))) :=
    (T.loss_onAxes_iff i (K.paint (i.trans e) h).mask_supported).mp
      (ex f F B K (i.trans e) h hh rfl).1
  have shrink {s : ℝ} (hs : s ≤ r) : (U xz s).rep * m xz r = m xz s :=
    K.restrict_mask (xz.trans e) hs

  -- Project to width h on endpoint seam. Thus x₀ too has high filtration.
  have proj : Q * P = Q := map_absorb _ (W.shrink _ hh')
  have endpoint := power_gain _ fP fM d sum proj (d := B * (h / (p : ℝ))) (by
    unfold Q M
    rw [← map_mul, shrink hh']
    exact cheap _)
  have fix : Q.act (x 0) = x 0 := by
    rw [← sx 0, ← LM.act_mul]
    rw [zero_add]
    unfold Q
    rw [← map_mul, Slot.rep_fix]
  rw [kernel, fix, zero_sub] at endpoint
  have head := T.geo.depth_neg.mp endpoint

  -- Project to path.
  have fL : T.geo.Raises L total 0 := by
    have aux i b := (T.loss_onAxes_iff i ((U i h).supported b 0)).mp ((U i h).filtered b 0)
    simpa only [L, path, neg_zero, add_zero] using (aux xy false).mul (aux yz true)
  have pr : L * onAxes xz (U xz (h + h)).rep = L := W.triangle T _ _
  have proj : L * P = L := absorb pr (map_absorb _ (W.shrink _ hr))
  have add : L * M =
      L * (onAxes xy (m xy h) + onAxes yz (m yz h)) := by
    unfold M
    conv_lhs => rw [← pr, mul_assoc, ← map_mul, shrink hr]
    exact K.add e h h
  have second := power_gain _ fP fM d sum proj (d := B * (h / (p : ℝ))) (by
    rw [add]
    simpa only [zero_add] using fL.mul ((cheap xy).add (cheap yz)))
  have third := fL.depth head
  rw [add_zero] at third
  simpa only [sub_add_cancel] using second.add third

lemma turnsImpl (W : Weft G) (T : G.Frame Tri) (h : ℝ) (hh : 0 < h)
    (ex : Excellent len p W (phase p h)) (ab : Abundant len p W T ((p : ℝ) * h)) :
    W.Turns T h := by
  let L := path (W.slot (T.along xy) h) (W.slot (T.along yz) h)
  let Q := onAxes xz (W.slot (T.along xz) h).rep
  change L * Q = L
  suffices ∀ v : Series Tri X, Q.act v = 0 → L.act v = 0 by
    apply LM.act_ext
    intro v
    rw [LM.act_mul, ← sub_eq_zero, ← map_sub]
    apply this
    unfold Q
    rw [map_sub, ← LM.act_mul, ← map_mul, Slot.rep_mul, sub_self]
  intro v hv
  obtain ⟨t, ht⟩ := T.geo.exists_depth v
  apply T.geo.zero_of_depth
  intro s
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have pos : 0 < h - h / (p : ℝ) := sub_pos.mpr (div_lt_self hh hp)
  obtain ⟨I, f, F, e, B, K, big, rfl, hs⟩ := ab ((s - t) / (h - h / (p : ℝ)))
  refine (path_gain hh ex f F e K hs v ht hv).mono ?_
  rw [← mul_sub]
  linarith [(div_le_iff₀ pos).mp big]

end Weft
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
