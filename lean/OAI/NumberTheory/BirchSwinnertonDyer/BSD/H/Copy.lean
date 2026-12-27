module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.OutputMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Zoom.Zoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Physical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {ι K D L : Type} [Finite L]

private theorem range_sandwich [NormedField K]
    {l : Lens ι K} {F A B : Reel ι K L} (hF : l.Good F)
    (h : l.Range F B 0 0) {e : ℝ}
    (lo : l.Each fun i p => (F i).price p ≤ (F i * A i).price p)
    (hi : l.Each fun i p => (F i * A i).price p ≤ (F i * B i).price p + e) :
    l.Range F A 0 e := by
  let C := F * B * Reel.cash (fun _ => e)
  have c : l.Each fun i p => (F i * A i).price p ≤ (C i).price p := by
    filter_upwards [hi] with i hi j
    change _ ≤ (F i * B i * Factor.cash e).price _
    rw [Factor.price_mul_cash]
    exact hi j
  have ce := h.good.cash (tendsto_const_nhds (x := e))
  have g := hF.sandwich ce.good (Q := F * A) lo c
  refine ⟨g, sub_nonneg.mpr (hF.mono g lo), ?_⟩
  rw [Lens.inc]
  apply (sub_le_sub_right (g.mono ce.good c) _).trans_eq
  rw [← sub_add_sub_cancel (l.press _) (l.press (F * B))]
  exact (congrArg₂ (· + ·) ce.eq h.eq).trans (add_zero _)

/-- BN readout via tents and physical recovery. -/
private theorem Keypad.readout [Finite D]
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Nonempty L]
    (k : Keypad D K) {z : L → D} {l : Lens ι K} {F : Reel ι K L}
    {c : ι → Base} {P : Page} {d : Plane} {r : ℝ} (hr : 0 < r)
    (hF : l.Good F) (hz : l.Holds F (locs c) z)
    (depth : ∀ᵐ q ∂Lam,
      (l.alg F c).DeepAt P q (min ⟪d,q⟫ r) (l.eval F c (k.key ∘ z))) :
    l.Range F (Reel.record (fun i => P.place (d + (c i).plane)) z) 0 0 := by
  let := Fintype.ofFinite D
  obtain ⟨B,hB⟩ := k.recovery (P := Point) z d 0 hr
  suffices est : ∀ h : ℝ, 0 < h →
      l.Range F (Reel.record (fun i => P.place (d + (c i).plane)) z) 0 (B * h) by
    have a := est 1 zero_lt_one
    refine ⟨a.good, a.lo, ?_⟩
    have lim : Tendsto (fun h => B * h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        (s := Set.Ioi (0:ℝ)) (a := 0)).const_mul B
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun h hh => (est h hh).hi)
  intro h hh
  let M := Mask.tent (d,-h) (0,r)
  have hp : M.Proper :=
    (Mask.tent_proper ..).mpr (Or.inl (by change -h < r; linarith))
  have bound (q) : M.profile q ≤ min ⟪d,q⟫ r := by
    simp only [M,Mask.tent_profile,Pair.eval,inner_zero_left]
    exact min_le_min (by linarith) (by linarith)
  have free : l.Range F (l.mask c P M (k.key ∘ z)) 0 0 := by
    refine hF.mask_free (hz.comp _) (fun _ => Deep.zero_iff.mpr (k.bound _))
      hp (Mask.integrable_excess ?_ (fun q => (bound q).trans (min_le_right ..))) ?_
    · simp [M, hh]
    · exact depth.mono fun q h => h.mono (bound q)
  refine range_sandwich hF free
    (.of_forall fun i j => Factor.le_price_record ..) ?_
  apply Lens.each_of
  filter_upwards [l.grow.eventually hB] with i hi p hp
  exact hi h hh.le p hp.realizes hp.temp _
    (P.isometry.comp (isometry_add_right _)) _

namespace Copy

private def numeric (p : Nat.Primes) : Keypad (ZMod p) (CPlus p) where
  key z := z.val
  bound z := IsUltrametricDist.norm_natCast_le_one _ _
  sep := by
    intro a b h
    have t : ‖(((a.val : ℤ) - b.val : ℤ) : ℚ_[p])‖ = 1 := by
      apply Padic.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Nat.prime_iff_prime_int.mp p.2).coprime_iff_not_dvd.mpr
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using sub_ne_zero.mpr h
    rw [← norm_algebraMap' (CPlus p)] at t
    simpa only [map_sub,map_natCast, Int.cast_sub, Int.cast_natCast] using t

omit [Finite L] in
private theorem pairRecord [CommMonoidWithZero K] {D₁ D₂ : Type}
    (c : ι → Point) (x : L → D) (y : L → D₁) (z : L → D₂)
    (h : ∀ a b, x a = x b ↔ y a = y b ∧ z a = z b) :
    Reel.record c x = Reel.record c y * (Reel.record c z : Reel ι K L) := by
  funext i
  let r : {E : Type} → (L → E) → Factor Point K L :=
    fun {_} => Factor.record (c i)
  have holds {E : Type} (u : L → E) : (r u).Holds (c i) u :=
    Factor.holds_record _ u
  have hxy : (r x).Holds (c i) y := fun _ _ e => ((h _ _).mp (holds x e)).1
  have hxz : (r x).Holds (c i) z := fun _ _ e => ((h _ _).mp (holds x e)).2
  have hy : (r y * r z).Holds (c i) y := (holds y).mul _
  have hz : (r y * r z).Holds (c i) z := (holds z).dvd (dvd_mul_left ..)
  have hyz : (r y * r z).Holds (c i) x := fun _ _ e => (h _ _).mpr ⟨hy e,hz e⟩
  calc
    r x = (r x * r y) * r z := by
      rw [show r x * r y = _ from hxy.mul_record]
      exact hxz.mul_record.symm
    _ = (r y * r z) * r x := by rw [mul_assoc,mul_comm]
    _ = _ := hyz.mul_record

private theorem digits (p : Nat.Primes) (k : ℕ) (a b : ℤ) :
    (a : ZMod ((p : ℕ)^(k+1))) = (b : ℤ) ↔
      (a : ZMod p) = (b : ℤ) ∧
      ((a / (p : ℕ) : ℤ) : ZMod ((p : ℕ)^k)) = (b / (p : ℕ) : ℤ) := by
  have pn : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_eq_intCast_iff, pow_succ', Nat.cast_mul]
  by_cases h : a ≡ b [ZMOD (p : ℕ)]
  · have eq : b - a = (p : ℕ) * (b / (p : ℕ) - a / (p : ℕ)) := by
      unfold Int.ModEq at h
      linear_combination Int.emod_add_mul_ediv a ((p : ℕ) : ℤ) -
        Int.emod_add_mul_ediv b ((p : ℕ) : ℤ) - h
    rw [and_iff_right h,Int.modEq_iff_dvd,eq,mul_dvd_mul_iff_left pn,Int.modEq_iff_dvd]
  · exact iff_of_false (fun e => h (e.of_dvd (dvd_mul_right ..))) (fun e => h e.1)


open BandAlg Font

variable {p : Nat.Primes} {P : Page} {q : Plane} {b : ℝ} {k : ℕ}

section
variable {A : BandAlg (CPlus p)} (m : Listener D A) {x y : D → ℤ}

/-- Germ depth depends only on the residue through the tested digits. -/
public theorem same_mod (h : ∀ i, (x i : ZMod ((p : ℕ)^k)) = y i) :
    A.GDepth P q k b (m.readZ x) ↔ A.GDepth P q k b (m.readZ y) := by
  apply GDepth.iff_of_sub
  apply GDepth.of_total
  rw [← map_sub, m.readZ_eq]
  apply m.depth_font
  intro i
  apply Depth.of_pow_dvd
  have e := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp (h i).symm)
  simpa only [Pi.sub_apply,Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Int.cast_pow] using
    (Int.cast_dvd_cast (α := Ink p) _ _ e)

/-- First digit recovers BN germ depth, capped at log p. -/
private theorem first
    (h : A.GDepth P q 1 b (m.readZ x)) :
    A.DeepAt P q (min b (Real.log p)) (m (fun i => x i)) := by
  rw [← m.ghost_readZ 0 x]
  intro a ha
  obtain ⟨U,hU,g⟩ := h a (lt_min_iff.mp ha).1
  exact ⟨U,hU, by rw [← ghost_zero_fontProj]; exact
    (Depth.ghost_zero (lt_min_iff.mp ha).2.le).mpr g⟩

end

variable [Nonempty L] {z : Zoom ι} {F : Reel ι (CPlus p) L}
    {c : ι → Base} {d : Base} {x : L → ℤ}

/-- Holding the residue at center and also at offset `d` implies the germ condition everywhere. -/
public theorem of_copy
    (v : z.Live F)
    (h : z.Holds F (locs c) (fun i => (x i : ZMod ((p : ℕ)^k))))
    (g : z.Holds F (locs (fun i => c i + d)) (fun i => (x i : ZMod ((p : ℕ)^k)))) :
    (z.alg F c).GDepth P q k (pitch d q) ((z.eval F c).readZ x) := by
  let r := fun i => (x i : ZMod ((p : ℕ)^k))
  apply (same_mod (y := fun i => (r i).val) (z.eval F c)
    (fun i => by simp [r])).mpr
  rw [← z.mic_readZ F c r (fun u => u.val), Listener.readZ_eq]
  have e : pitch d q = 0 - ⟪Base.plane (-d),q⟫ := by
    simp [pitch, inner_neg_left]
  rw [e]
  apply (v.moves g h (.of_forall (by intro; simp))).gDepth
  exact GDepth.zero_bound


/-- Germ condition persists in larger contexts (the common special case of
literal factor divisibility; for general morphisms use `Live.refines`). -/
private theorem persist {G : Reel ι (CPlus p) L}
    (v : z.Live F) (w : z.Live (F*G))
    (h : z.Holds F (locs c) x)
    (g : (z.alg F c).GDepth P q k b ((z.eval F c).readZ x)) :
    (z.alg (F*G) c).GDepth P q k b ((z.eval (F*G) c).readZ x) := by
  rw [← z.mic_readZ F c x (fun i => i), Listener.readZ_eq] at g
  rw [← z.mic_readZ (F*G) c x (fun i => i), Listener.readZ_eq]
  exact (v.refines_dvd w h (.of_forall (fun _ => dvd_mul_right ..))).gDepth g

omit [Finite L] [Nonempty L] in
private theorem tail {A : BandAlg (CPlus p)} (m : Listener L A)
    (hx : A.GDepth P q (k+1) b (m.readZ x))
    (hy : A.GDepth P q (k+1) b (m.readZ (fun i => (x i : ZMod p).val))) :
    A.GDepth P q k b (m.readZ (fun i => x i / (p : ℕ))) := by
  apply GDepth.p_mul.mp
  rw [Algebra.smul_def,map_natCast,← map_natCast m.readZ,← map_mul]
  have e : (p : ℕ) * (fun i => x i / (p : ℕ)) =
      x - (fun i => ((x i : ZMod p).val : ℤ)) := by
    ext i
    simp only [Pi.mul_apply,Pi.natCast_apply,Pi.sub_apply,ZMod.val_intCast]
    exact (eq_sub_iff_add_eq'.mpr (Int.emod_add_mul_ediv ..))
  rw [e,map_sub]
  exact hx.sub hy


variable {l : Lens ι (CPlus p)}

private theorem first_copy
    (v : l.Good F) (h : l.Holds F (locs c) x)
    (g : ∀ᵐ q ∂Lam, (l.alg F c).GDepth P q 1 (pitch d q) ((l.eval F c).readZ x)) :
    l.Range F (Reel.record (locs (fun i => c i + d)) (fun i => (x i : ZMod p))) 0 0 := by
  have place : locs (fun i => c i + d) = (fun i => P.place (d.plane + (c i).plane)) := by
    ext1 i
    rw [← map_add,add_comm d]
    exact (P.place_ofBase _).symm
  rw [place]
  apply (numeric p).readout (Ink.logp_pos p) v (h.comp _)
  let y := fun i => ((x i : ZMod p).val : ℤ)
  have ey : (numeric p).key ∘ (fun i => (x i : ZMod p)) =
      (fun i => (y i : CPlus p)) := by
    ext i
    exact (Int.cast_natCast _).symm
  filter_upwards [g] with q g
  rw [ey]
  apply first
  apply (same_mod (x := x) (l.eval F c) ?_).mp g
  intro i
  simp [y]


private theorem full
    (v : l.Good F) (h : l.Holds F (locs c) x)
    (g : ∀ᵐ q ∂Lam, (l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x)) :
    l.Range F (Reel.record (locs (fun i => c i + d))
      (fun i => (x i : ZMod ((p : ℕ)^k)))) 0 0 := by
  induction k generalizing F x with
  | zero =>
    have e : (fun i => (x i : ZMod 1)) = fun _ => 0 :=
      funext (fun _ => Subsingleton.elim ..)
    rw [pow_zero,e,Reel.record_const]
    exact v.one
  | succ k ih =>
    let c' := locs (fun i => c i + d)
    let r := fun i => (x i : ZMod p)
    let u := fun i => x i / (p : ℕ)
    rw [pairRecord _ _ r (fun i => (u i : ZMod ((p : ℕ)^k)))
      (fun _ _ => digits p k _ _)]
    let G := Reel.record c' r (K := CPlus p)
    have a : l.Range F G 0 0 :=
      first_copy v h (g.mono fun _ t => t.mono (by omega) le_rfl)
    rw [← add_zero (0:ℝ)]
    apply a.mul
    apply ih a.good ((h.mul G).comp (· / (p : ℕ)))
    filter_upwards [g] with q g
    have hr : l.Holds (F*G) c' r := (l.holds_record c' r).mul_left F
    let n := fun z : ZMod p => ((z.val : ℤ) : ZMod ((p : ℕ)^(k+1)))
    exact tail _ (persist v.live a.good.live h g)
      (of_copy a.good.live ((h.mul G).comp (fun i => n i)) (hr.comp n))


/-- It suffices to test through one shell, by Frobenius invariance. -/
public theorem extend (S : Shell p) {A : BandAlg (CPlus p)} (m : Listener D A)
    {y : D → ℤ}
    (g : ∀ᵐ q ∂S.μ, A.GDepth P q k (pitch d q) (m.readZ y)) :
    ∀ᵐ q ∂Lam, A.GDepth P q k (pitch d q) (m.readZ y) := by
  apply (S.ae_shell_iff _).mpr
  intro j
  filter_upwards [g] with q g
  simpa only [m.phi_readZ,pitch,real_inner_smul_right] using (GDepth.phi j).mpr g

/-- The copying criterion. Record the residue of `x` for free at offset
`d` if the germ test holds. It suffices
that the *residue* be held at center; test on any integer lift and on
any one shell. -/
public theorem free (S : Shell p)
    (v : l.Good F)
    (h : l.Holds F (locs c) (fun i => (x i : ZMod ((p : ℕ)^k))))
    (g : ∀ᵐ q ∂S.μ, (l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x)) :
    l.Range F (Reel.record (locs (fun i => c i + d))
      (fun i => (x i : ZMod ((p : ℕ)^k)))) 0 0 := by
  let y := fun i => ((x i : ZMod ((p : ℕ)^k)).val : ℤ)
  have e (i) : (x i : ZMod ((p : ℕ)^k)) = y i := by simp [y]
  rw [funext e]
  apply full v (h.comp (fun z => (z.val : ℤ)))
  exact extend S _ (g.mono fun _ t => (same_mod _ e).mp t)

end Copy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
