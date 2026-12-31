module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Unscale

/-!
## Aligned transport

Completion of kit laws. In extricating comparison from
platforms we may have a Z-power fee; that is harmless since
tests on finite legs invert Z.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]
variable {T : Test p A}

omit [Fintype ι] [DecidableEq ι] in
lemma transp_pair_span {a b : A} {M N : Sq ι A}
    (h : ∀ {J : Type u} [CommRing J] (l : A →+* J), l a = 0 → l b = 0 → M.map l = N.map l) :
    ∃ P Q, M - N = a • P + b • Q := by
  have e := h (Ideal.Quotient.mk (Ideal.span {a, b}))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  choose c d t using fun i j => Ideal.mem_span_pair.mp (Ideal.Quotient.eq.mp (Matrix.ext_iff.mpr e i j))
  exact ⟨Matrix.of c, Matrix.of d, Matrix.ext fun i j => by
    change M i j - N i j = a * c i j + b * d i j
    rw [← t]; ring⟩

lemma transp_extendQ_inc (x : AinfC p →+* A) (a) :
    extendQ x (incQ p a) = valR p A (x a) := IsLocalization.Away.lift_eq ..

lemma transp_val_p_unit (p : ℕ) (A : Type*) [CommRing A] : IsUnit (p : RatR p A) := by
  rw [← map_natCast (valR p A) p]
  exact IsLocalization.Away.algebraMap_isUnit _

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

lemma decode_probe {x : AinfC p →+* A} {l : AQ p →+* A} (eq : ∀ a, l (incQ p a) = x a)
    (z : l (F.kit.leg f) = 0) (i) :
    ∃ P, S.Germ f x P∧ (F.kit.decode f i).map l = (F.read f i).map P := by
  change l (xi p f ^ s.w) = 0 at z
  obtain ⟨P, e⟩ := (S.touch_jet f s.w).lift l z
  refine ⟨P, ⟨fun _ => (e _).trans (eq _), s.w, ?_⟩, ?_⟩
  · rw [← S.edge_xi f, ← map_pow, ← map_pow, e, z]
  · rw [← mmap_flat e]
    exact (F.decode_spec f i).spec P (by rw [e, z])

variable {F}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}
variable (D : S.Sees) (h : T.Sound) {i : ℤ} (hi : T.Clean i)

include D

lemma Platform.factor_loc (run : h.bench.Run i x y) (pl : F.Platform h.bench i x y c M) (uc : IsUnit (T.loc c)) :
    ∃ U, M.map T.loc = T.loc c • U ∧
      ∀ {d N}, F.Platform h.bench i x y d N → N.map T.loc = T.loc d • U := by
  let U := back (T.loc c) • M.map T.loc
  have e : M.map T.loc = T.loc c • U := by rw [show U = _ from rfl, ← mul_smul, mul_back uc, one_smul]
  refine ⟨_, e, fun {d N} pn => ?_⟩
  have t := pl.smul d
  rw [mul_comm] at t
  have ne := (pn.smul c).unique D run t
  exact smul_cancel uc.isRegular (by rw [← mmap_smul, ne, mmap_smul, e, smul_comm])

include h hi

lemma pay_more {Mv} (hm : F.kit.Moves T i Mv) (e : M.map T.loc = T.loc c • Mv) :
    ∃ n : ℕ, F.Platform h.bench i T.x T.y (T.Z ^ n * c) (T.Z ^ n • M) := by
  obtain ⟨n, hz⟩ := F.kit.fee_z h
  obtain ⟨N, pn⟩ := F.forward D h hi hz
  have uz : IsUnit (T.loc (T.Z ^ n)) := by rw [map_pow]; exact T.Z_unit.pow n
  obtain ⟨U, t, _⟩ := pn.factor_loc D h (h.run hi) uz
  rw [hm.unique (pn.moves D h hi uz t) (F.basic D) h] at e
  have g := pn.smul c
  rw [mul_comm] at g
  refine ⟨n, ?_⟩
  have eq : T.Z ^ n • M = c • N := mmap_inj h.loc_inj (by rw [mmap_smul, mmap_smul, t, e, smul_comm])
  rw [eq]
  exact g

lemma pay_seam {Mv} (hm : F.kit.Moves T i Mv) (e : M.map T.loc = T.loc c • Mv) :
    F.Seam i T.x T.y c M := by
  obtain ⟨n, pl⟩ := pay_more D h hi hm e
  intro J _ l f hf P Q hx hy
  have pu : IsUnit (p : J) := by simpa using S.punit.map P
  have zu : IsUnit (l (T.Z ^ n)) := by rw [map_pow]; exact (germ_z pu hx.nil_ξ).pow n
  have t := pl.seam D (h.run hi) l hf hx hy
  rw [mmap_smul, Matrix.mul_smul, map_mul, mul_smul] at t
  exact smul_cancel zu.isRegular t

lemma pay_compare {Mv} (hm : F.kit.Moves T i Mv) (e : M.map T.loc = T.loc c • Mv) (hf : f < i) :
    ∃ H G, (F.kit.decode f i).map T.xQ * M.map (valR p A)
      - valR p A c • (F.kit.decode f i).map T.yQ
      = T.xQ (F.kit.leg f) • H + T.yQ (F.kit.leg f) • G := by
  refine transp_pair_span fun {J} _ l zx zy => ?_
  let r := l.comp (valR p A)
  obtain ⟨P, hx, px⟩ := F.decode_probe (x := r.comp T.x) (l := l.comp T.xQ)
    (fun _ => congrArg l (transp_extendQ_inc T.x _)) zx i
  obtain ⟨Q, hy, qy⟩ := F.decode_probe (x := r.comp T.y) (l := l.comp T.yQ)
    (fun _ => congrArg l (transp_extendQ_inc T.y _)) zy i
  rw [Matrix.map_mul, mmap_smul, mmap_comp, mmap_comp, mmap_comp, px, qy]
  exact pay_seam D h hi hm e r (WithBot.coe_lt_coe.mpr hf) hx hy

variable (F)

lemma transport : ∃ Mv, F.kit.Transports T i Mv := by
  obtain ⟨n, c⟩ := F.kit.fee_z h
  obtain ⟨M, pm⟩ := F.forward D h hi c
  obtain ⟨N, pn⟩ := F.backward D h hi c
  have u : IsUnit (T.loc (T.Z ^ n)) := by rw [map_pow]; exact T.Z_unit.pow n
  obtain ⟨Mv, m, cm⟩ := pm.factor_loc D h (h.run hi) u
  obtain ⟨U, r, cr⟩ := pn.factor_loc D h (h.run hi).symm u
  have prod : Mv * U = 1 := by
    have e := congrArg (fun X => Matrix.map X T.loc) (pm.product D (h.run hi) pn)
    rw [Matrix.map_mul, mmap_smul, map_mul, mmap_one, m, r, Matrix.smul_mul, Matrix.mul_smul, ← mul_smul] at e
    exact smul_cancel (u.mul u).isRegular e
  have moves := pm.moves D h hi u m
  refine ⟨_, moves, ?_, ⟨_, mul_eq_one_comm.mp prod, prod, ?_⟩, fun hf e => pay_compare D h hi moves e hf⟩
  · exact fun hc => (F.forward D h hi hc).imp fun _ => cm
  · exact fun {_} hc => (F.backward D h hi hc).imp fun _ => cr

omit h hi in
theorem sound : F.kit.Sound.{u} := ⟨F.basic D, F.decodes D, fun _ h _ hi => F.transport D h hi⟩

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
