module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Neighbors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Deck

/-!
# Iwahori q-expansion formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E GF

namespace Stage

variable {q : Nat.Primes} (s : Stage q)

lemma widthG (k : Khat) : Width s.G (includeG k) s.N := Width.principal le_rfl k

lemma widthAll (k : Khat) : Width s.I (includeG k) (s.N*q.val) :=
  Width.principal s.FI k

variable {k : Khat} (hk : k q = 1)

include hk

lemma widthI : Width s.I (includeG k) s.N := by
  apply Width.of_upper s.pos
  have h : ratG (GQ.upper s.N) = includeG (Khat.upper s.N) := by
    simpa using rat_upper_int s.N
  rw [h, ← map_inv, ← map_mul, ← map_mul]
  apply Level.mem_compact.mpr
  intro l
  rcases eq_or_ne l q with rfl|hl
  · simp [hk, mem_iw]
  · rw [s.I_ne hl]
    refine (Level.mem_compact (K := s.G)).mp ?_ l
    simp [G, Level.mem_principal]

lemma tagR_mul : (tagR q * k) q = 1 := by simp [hk]

/-- Choose the plus tag `tagR q * k` rather than `D σ * k`: the
difference on the q-component is absorbed at Iwahori level. -/
lemma eval_tagR (f : E s.I) :
    eval (includeG (D (atGal q (Fq q)) * k)) f =
    eval (includeG (tagR q * k)) f := by
  apply eval_same_int
  rw [Level.mem_compact]
  intro l
  rcases eq_or_ne l q with rfl|hl
  · simp [hk,D_apply,mem_iw]
  · have e : cycHat (atGal q (Fq q)) l = primeUnit q l :=
      Units.ext (by rw [cycHat_Fq hl, primeUnit_ne hl])
    simp only [Pi.mul_apply, Pi.inv_apply]
    simp [tagR,D_apply,e,-mul_inv_rev]

lemma series_frob (f : E s.I) :
    (s.widthI hk).series (E.gal s.I (atGal q (Fq q)) f) =
    coeffMap (atGal q (Fq q)) ((s.widthI (tagR_mul hk)).series f) := by
  rw [Width.series_gal_int, Width.series_eq, eval_tagR s hk, Width.series_eq]

lemma series_w_pull (f : E s.G) :
    (s.widthI (tagR_mul hk)).series (s.w (E.pull s.IG f)) =
    dilate q.val ((s.widthG k).series f) := by
  apply (Width.hasQ _ _).unique
  rw [eval_w,eval_pull,weyl_eq, ← mul_assoc,
    eval_fixed _ _ (show hereK q GL2.swap ∈ s.G.sub from by simp),
    ← neighbor_none, eval_neighbor_none (tagR_mul hk), inv_mul_cancel_left]
  exact hasQL ((s.widthG k).hasQ f) q

lemma eval_swap (f : E s.I) :
    eval (includeG k * hereK q GL2.swap) f =
    GF.F.slash (GQ.diagR q) (eval (includeG (tagR q * k)) (s.w f)) := by
  have e := tag_diagR (tagR_mul hk)
  rw [inv_mul_cancel_left] at e
  rw [eval_w, weyl_eq, ← mul_assoc, e,mul_assoc, eval_rat,
      ← GF.F.slash_mul, inv_mul_cancel, GF.F.slash_one]

omit hk in
/-- The neighbor tagged by a mod-q integer. -/
def side (q : Nat.Primes) (k : Khat) (i : ZMod q) : Khat :=
  k * hereHat q (iwRep q (some i))

lemma series_side (f : E s.I) {i : ZMod q} {b : ℤ}
    (hb : (s.N : ℤ) ∣ b) (hi : (b : ZMod q) = i) :
    (s.widthAll (side q k i)).series f =
    scale (spin (s.N*q.val) b) ((s.widthI (tagR_mul hk)).series (s.w f)) := by
  apply (Width.hasQ _ _).unique
  rw [side,map_mul,include_hereHat,
      eval_same f (iw_coset_tag hk hb hi), eval_rat, eval_swap s hk,
      GQ.inv_upper, GF.F.mer_slash]
  exact (hasQR ((s.widthI (tagR_mul hk)).hasQ _) q).upper _

lemma series_inertia {τ : Gq q} (hτ : τ ∈ Iq q) (f : E s.I) :
    (s.widthI hk).series (E.gal s.I (atGal q τ) f) =
    coeffMap (atGal q τ) ((s.widthI hk).series f) := by
  rw [Width.series_gal_int, Width.series_eq, Width.series_eq]
  congr 2
  apply eval_same_int
  rw [Level.mem_compact]
  intro l
  rcases eq_or_ne l q with rfl|hl
  · simp [hk,D_apply,mem_iw]
  · simp [D_inertia hτ hl]

omit hk

lemma tags (l : Khat) :
    ∃ k : Khat, k q = 1 ∧ k⁻¹*l ∈ s.G.compact ∧
    (k⁻¹*l ∈ s.I.compact ∨ ∃ i, (side q k i)⁻¹*l ∈ s.I.compact) := by
  let k := l * (hereHat q (l q))⁻¹
  have e : k⁻¹*l = hereHat q (l q) := by simp [k]
  refine ⟨k,by simp [k],by simp [e],?_⟩
  obtain ⟨_|i,h⟩ := (iw_reps q).cover (l q) trivial
  · left
    simpa [e] using h
  · right
    refine ⟨i, ?_⟩
    rw [side,mul_inv_rev,mul_assoc,e,← map_inv,← map_mul]
    rwa [hereHat_mem,s.I_self]

lemma row : Corr s.I s.G (fun i => hereK q (iwRep q i)) := .reps (Level.iw_reps s.G_self)

lemma eval_prod (f : E s.I) (k : Khat) :
    eval (includeG k) (s.row.prod f) =
    eval (includeG k) f * ∏ i, eval (includeG (side q k i)) f := by
  rw [Corr.eval_prod,Fintype.prod_option]
  simp [side,include_hereHat,-iwRep_some]

lemma eval_sum (f : E s.I) (k : Khat) :
    eval (includeG k) (s.row.sum f) =
    eval (includeG k) f + ∑ i, eval (includeG (side q k i)) f := by
  rw [Corr.eval_sum,Fintype.sum_option]
  simp [side,include_hereHat,-iwRep_some]

end Stage

open scoped LaurentSeries

lemma q_prod {ι : Type*} {f : ι → Mer} {d : ℕ} (hd : 0 < d)
    {s : ι → ℂ⸨X⸩} (h : ∀ i, (f i).HasQ d (s i)) (S : Finset ι) :
    (∏ i ∈ S, f i).HasQ d (∏ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Mer.q_one hd
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma q_sum {ι : Type*} {f : ι → Mer} {d : ℕ} (hd : 0 < d)
    {s : ι → ℂ⸨X⸩} (h : ∀ i, (f i).HasQ d (s i)) (S : Finset ι) :
    (∑ i ∈ S, f i).HasQ d (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Mer.q_zero hd
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

namespace Stage

variable {q : Nat.Primes} (s : Stage q)

lemma series_row_prod (f : E s.I) (k : Khat) :
    (s.widthAll k).series (E.pull s.IG (s.row.prod f)) =
    (s.widthAll k).series f * ∏ i, (s.widthAll (side q k i)).series f := by
  apply (Width.hasQ _ _).unique
  rw [eval_pull,s.eval_prod,map_mul,map_prod]
  exact (Width.hasQ _ _).mul (q_prod (NeZero.pos _) (fun _ => Width.hasQ _ _) _)

lemma series_row_sum (f : E s.I) (k : Khat) :
    (s.widthAll k).series (E.pull s.IG (s.row.sum f)) =
    (s.widthAll k).series f + ∑ i, (s.widthAll (side q k i)).series f := by
  apply (Width.hasQ _ _).unique
  rw [eval_pull,s.eval_sum,map_add,map_sum]
  exact (Width.hasQ _ _).add (q_sum (NeZero.pos _) (fun _ => Width.hasQ _ _) _)

/-- Multiplicative norm connecting levels. -/
def Tr {m : ℕ} : Kummer m s.I →+ Kummer m s.G := Kum.map s.row.prod

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage
