module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Tile

/-!
# Tile jet calculations

Low and high comparison congruences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : Tile p R} {K : Kit p ι}
variable {N : ℕ} {F : Matrix ι ι R}

lemma Dnq_comp (h : K.Basic) {u q b : ℤ} (uq : u ≤ q) (qb : q ≤ b) :
    Dnq K u q * Dnq K q b = Dnq K u b := by
  rw [Dnq,Dnq,← Matrix.map_mul,h.dn_comp (WithBot.coe_le_coe.mpr uq) (WithBot.coe_le_coe.mpr qb)]

lemma triple (h : K.Basic) {u q b : ℤ} (uq : u ≤ q) (qb : q ≤ b) :
    Upq K u q * Dnq K u b * Upq K q b = Jq p u b ^ K.w • 1 := by
  rw [← Dnq_comp h uq qb, ← Matrix.mul_assoc,Upq_Dnq h uq,Matrix.smul_mul,
      Matrix.one_mul,Matrix.smul_mul,Dnq_Upq h qb,smul_smul,
      ← mul_pow,Jq_comp p uq qb]

variable {S : Type} [CommRing S] {i j : ℤ}

namespace Tile

abbrev Dx (t : Tile p R) (K : Kit p ι) (i : ℤ) := (K.decode i t.q).map t.x

/-! Decoding before the cleared frame-to-frame transport. -/

lemma Good.low_pre (h : t.Good) (hb : K.Basic) (hd : K.Decodes)
    (hi : i ∈ Finset.Ico t.l t.u)
    (f : RatR p R →+* S) (e : f (t.x (K.leg i)) = 0) :
    (t.DR K * t.P K).map f = f (t.H ^ K.w) • (t.Dx K i).map f := by
  let g := f.comp t.x
  have compat :
      (K.decode i t.q).map g * (Upq K t.u t.q).map g =
        f (t.A ^ K.n) • (Dq K t.l t.u).map g := by
    rw [Dq_spec K hi g e,← Matrix.map_mul,Upq,
        (hd.compat (leg_hi hi) (WithBot.coe_le_coe.mpr h.uq)).spec g e,mmap_smul,map_pow,map_pow]
    rfl
  rw [P,DR,Matrix.mul_smul,mmap_smul,← Matrix.map_mul,mmap_comp,Matrix.map_mul,
      Matrix.map_mul,← Matrix.smul_mul,← Matrix.smul_mul,← compat]
  rw [Matrix.mul_assoc _ _ ((Dnq K t.u t.b).map _),Matrix.mul_assoc,
      ← Matrix.map_mul (L := Upq K t.u t.q), ← Matrix.map_mul, triple hb h.uq h.qb,
      mmap_smul,mmap_one,Matrix.mul_smul,Matrix.mul_one]
  rw [map_pow,map_pow]
  rfl

lemma Good.high_pre (h : t.Good) (hd : K.Decodes)
    (hi : i ∈ Finset.Ico t.u t.q)
    (f : RatR p R →+* S) (e : f (t.x (K.leg i)) = 0) :
    (t.DH K * t.P K).map f = f (t.H ^ K.n) • (t.Dx K i).map f := by
  have hi' : i ∈ Finset.Ico t.u t.b := Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le h.qb⟩
  rw [DH,P,Matrix.mul_smul,mmap_smul,← Matrix.map_mul,mmap_comp,Matrix.map_mul,
      Dq_spec K hi' (f.comp t.x) e,← Matrix.map_mul,Upq,
      (hd.compat (leg_hi hi) (WithBot.coe_le_coe.mpr h.qb)).spec (f.comp t.x) e,
      mmap_smul,map_pow (f.comp t.x),smul_smul]
  rw [← h.factor,mul_pow,map_mul,map_pow f t.B]
  rfl

lemma aligned_leg (t : Tile p R) (K : Kit p ι) (j : ℤ) :
    t.y (K.leg j) = t.T.yQ (K.leg (j+t.d)) := by
  rw [Kit.leg,Kit.leg,map_pow,map_pow]
  exact congrArg (· ^ K.w) (leaf_Xiq _ _ _)

lemma y_spec (hd : K.Decodes) (hj : j ∈ Finset.Ico t.r t.v)
    (f : RatR p R →+* S) (e : f (t.y (K.leg j)) = 0) :
    (t.DY K).map f = ((K.decode (j+t.d) t.q).map t.T.yQ).map f := by
  rw [DY,mmap_comp,Dq_spec K hj (f.comp t.y) e]
  rw [aligned_leg] at e
  exact (hd.covariant t.d (leg_hi hj)).spec (f.comp t.T.yQ) e

/-! Comparison through the cleared transport. -/

lemma Good.compare (h : t.Good) (hd : K.Decodes) (hm : t.Marked K N F)
    (hi : i < t.q) (hj : j ∈ Finset.Ico t.r t.v) (f : RatR p R →+* S)
    (ex : f (t.x (K.leg i)) = 0) (ey : f (t.y (K.leg j)) = 0) :
    (t.Dx K i).map f * (F.map (valR p R)).map f =
      f (t.Z ^ N) • (t.DY K).map f := by
  by_cases align : i = j+t.d
  · subst i
    rw [y_spec hd hj f ey]
    rw [aligned_leg] at ey
    obtain ⟨M,transport,clear⟩ := hm.clears
    obtain ⟨L,B,r⟩ := transport.compare hi clear
    apply sub_eq_zero.mp
    rw [← Matrix.map_mul,← t.Z_pow,← mmap_smul,← mmap_sub,Dx,x,r,
        Matrix.map_add f (map_add f),mmap_smul,mmap_smul,ey]
    unfold x at ex
    rw [ex,zero_smul,zero_smul,add_zero]
  · have cp : IsCoprime (t.x (K.leg i)) (t.y (K.leg j)) := by
      rw [Kit.leg,Kit.leg,map_pow,map_pow]
      exact (leaf_miss h.sound align).pow
    obtain ⟨a,b,r⟩ := cp.map f
    rw [ex,ey,mul_zero,mul_zero,add_zero] at r
    have := subsingleton_of_zero_eq_one r
    exact Subsingleton.elim ..

lemma mapped (K : Kit p ι) {l u : ℤ} (h : l ≤ u) (f : AQ p →+* S) :
    Shards (f (Jq p l u) ^ K.w) (Finset.Ico l u) (fun i => f (K.leg i)) := by
  rw [← map_pow]
  exact ((shards p h).pow _).map f

lemma Good.low (h : t.Good) (hb : K.Basic) (hd : K.Decodes)
    (hm : t.Marked K N F) (k j) :
    in2 (t.X^K.w) (t.Y^K.w)
      ((t.DR K * t.C K F - (t.H^K.w * t.Z^N) • t.DY K) k j) := by
  apply (mapped K h.lu t.x).double (mapped K h.rv t.y)
  intro i hi i' hi' S _ f ex ey
  apply test_entry
  rw [C,← Matrix.mul_assoc,Matrix.map_mul,h.low_pre hb hd hi f ex,Matrix.smul_mul,
      h.compare hd hm ((Finset.mem_Ico.mp hi).2.trans_le h.uq) hi' f ex ey,
      smul_smul,mmap_smul,map_mul]

lemma Good.high_overlap (h : t.Good) (hd : K.Decodes)
    (hm : t.Marked K N F) (k j) :
    t.A^K.w ∣ (t.DH K * t.C K F - (t.H^K.n * t.Z^N) • t.DY K) k j := by
  apply (mapped K h.uq t.x).test
  intro i hi S _ f ex
  have ey : f (t.y (K.leg (i-t.d))) = 0 := by
    apply test_dvd f ex
    rw [Kit.leg,Kit.leg,map_pow,map_pow]
    exact pow_dvd_pow_of_dvd (leaf_aligned h.clean (Finset.mem_Ico.mp hi).1
      (sub_add_cancel i t.d).symm).dvd _
  apply test_entry
  rw [C,← Matrix.mul_assoc,Matrix.map_mul,h.high_pre hd hi f ex,Matrix.smul_mul,
      h.compare hd hm (Finset.mem_Ico.mp hi).2 (h.covers hi) f ex ey,
      smul_smul,mmap_smul,map_mul]

lemma Good.high_top (h : t.Good) (hb : K.Basic) (hd : K.Decodes)
    (F : Matrix ι ι R) (k j) :
    t.B ^ K.wtNat k ∣ (t.DH K * t.C K F) k j := by
  rw [C,P,← Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,DH,← Matrix.map_mul,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro a _
  apply dvd_mul_of_dvd_left
  rw [B,← map_pow]
  exact map_dvd _ (Dq_image hb hd h.uq h.qb _ _)

lemma Good.high (h : t.Good) (hb : K.Basic) (hd : K.Decodes)
    (hm : t.Marked K N F) (k) :
    ∃ g, (t.H^K.wtNat k ∣ g * t.Y^short K k) ∧
      ∀ j, t.H^K.wtNat k ∣ (t.DH K * t.C K F) k j - g * t.DY K k j := by
  let c := t.H^K.n * t.Z^N
  have n : t.A^K.n ∣ c :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ⟨_,h.factor.symm⟩ _) _
  let a := t.A^K.wtNat k
  let b := t.B^K.wtNat k
  rw [show t.H^K.wtNat k = a*b by rw [← h.factor,mul_pow]]
  have cp : IsCoprime a b := h.cop.pow
  obtain ⟨u,v,r⟩ := id cp
  let g := v*b*c
  have bg : b ∣ g := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  refine ⟨g,cp.mul_dvd ?_ (dvd_mul_of_dvd_left bg _),
    fun j => cp.mul_dvd ?_ (dvd_sub (h.high_top hb hd F k j) (dvd_mul_of_dvd_left bg _))⟩
  · refine dvd_trans (pow_dvd_pow t.A (short_add K k)) ?_
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right n _) (pow_dvd_pow_of_dvd h.dvd _)
  · apply dvd_of_test
    intro S _ f e
    have vg : f g = f c := by
      have := congrArg f r
      rw [map_add,map_mul,e,mul_zero,zero_add,map_one] at this
      rw [show g = v*b*c from rfl,map_mul,this,one_mul]
    rw [map_sub,map_mul,vg,← map_mul,← map_sub]
    exact test_dvd f e (dvd_trans (pow_dvd_pow _ (wtNat_le hb k)) (h.high_overlap hd hm k j))

/-! Movement is surjective modulo X. -/

lemma Good.right (h : t.Good) (hb : K.Basic) (hm : t.Marked K N F) :
    ∃ c, ∃ L : Matrix ι ι (RatR p R), IsCoprime t.X c ∧ t.C K F * L = c • (1 : Matrix ι ι _) := by
  obtain ⟨M,hM,hF⟩ := hm.clears
  obtain ⟨M',-,inv,clear⟩ := hM.inverse
  obtain ⟨G,hG⟩ := clear hm.fee
  have FG : F * G = (t.T.Z ^ N)^2 • 1 := by
    have : (F * G).map t.T.loc = ((t.T.Z ^ N)^2 • (1 : Matrix ι ι R)).map t.T.loc := by
      rw [Matrix.map_mul,hF,hG,Matrix.smul_mul,Matrix.mul_smul,inv,
          smul_smul,mmap_smul,mmap_one,pow_two,map_mul]
    exact Matrix.ext fun i j => h.sound.loc_inj (Matrix.ext_iff.mpr this i j)
  have UP :
      (Upq K t.q t.b).map t.x * (Dnq K t.q t.b).map t.x = t.B^K.w • 1 := by
    rw [← Matrix.map_mul,Upq_Dnq hb h.qb,mmap_smul,mmap_one,map_pow]
  refine ⟨(t.Z^N)^2 * (t.A^K.n * t.B^K.w),
    G.map (valR p R) * (Dnq K t.q t.b).map t.x,?_,?_⟩
  · exact (((Jq_z p h.lu).map t.x).pow_right.pow_right).mul_right
      (((Jq_sep p h.lu le_rfl h.uq).map t.x).pow_right.mul_right
        ((Jq_sep p h.lu h.uq h.qb).map t.x).pow_right)
  · rw [C,Matrix.mul_assoc,← Matrix.mul_assoc (F.map _),← Matrix.map_mul,FG,
        mmap_smul,mmap_one,map_pow,t.Z_pow,Matrix.smul_mul _ 1,Matrix.one_mul,
        Matrix.mul_smul,P,Matrix.smul_mul,UP,smul_smul (t.A^K.n),smul_smul]

theorem Good.pact (h : t.Good) (hb : K.Basic) (hd : K.Decodes) (hm : t.Marked K N F) :
    Pact K.w K.wtNat (short K) t.X t.Y t.H (t.Z^N)
      (t.DR K) (t.DH K) (t.DY K) (t.C K F) where
  low := h.low hb hd hm
  high := h.high hb hd hm
  surge := by
    obtain ⟨c,L,⟨a,b,r⟩,e⟩ := h.right hb hm
    refine ⟨b • L, fun i j => ?_⟩
    rw [Matrix.mul_smul,e,smul_smul]
    apply dvd_of_test
    intro S _ f ex
    apply test_entry
    have := congrArg f r
    rw [map_add,map_mul,ex,mul_zero,zero_add,map_one] at this
    rw [mmap_smul,this,one_smul]

end Tile

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
