module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Spot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Sheet

/-!
# Edge root depth eventually covers any leaf charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF Filter
variable {p : ℕ} [Fact p.Prime]

lemma phi_pays (d : ℤ) : ∃ n : ℕ, phi p d (z p) ∣ z p ^ n := by
  rcases le_total 0 d with h|h
  · exact ⟨_,dvd_of_eq (by simpa only [phi_zero] using (phi_z_pow p h).symm)⟩
  · have e := phi_z_pow p h
    rw [phi_zero] at e
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact dvd_trans (dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) (dvd_of_eq e)

lemma pays {R : Type} [CommRing R] {T : Test p R} (h : T.Sound) (d : ℤ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (leaf T d) (Zq p ^ k) ∣ T.xQ (Zq p ^ n) := by
  obtain ⟨i,w⟩ := phi_pays (p := p) d
  obtain ⟨c,g⟩ := h.ratio_rev
  filter_upwards [eventually_ge_atTop (i*k+c)] with n hn
  rw [map_pow,map_pow,Zq,leaf_inc,Test.xQ,extend_inc,
    ← map_pow (valR p R),← map_pow (valR p R)]
  apply map_dvd
  refine dvd_trans ?_ ((g (i*k)).trans (pow_dvd_pow _ hn))
  rw [pow_mul,Test.Y,← map_pow T.y _ i]
  exact pow_dvd_pow_of_dvd (map_dvd T.y w) k

variable {V U W : Type} [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
variable {m : Mesh (Torch p) V}

lemma Atlas.damping (A : Atlas m) (k : ℕ) :
    ∃ n : ℕ, ran (m.x (Panel.depth p ^ n)) ≤ ran (m.y (Panel.depth p ^ k)) := by
  have : ∀ᶠ n : ℕ in atTop, ∀ i,
      A.y (Panel.depth p ^ k) i ∣ A.x (Panel.depth p ^ n) i :=
    eventually_all.mpr fun i => pays (A.ok i).sound _ k
  obtain ⟨n,h⟩ := this.exists
  exact ⟨n,by
    rw [A.match_x,A.match_y]
    · exact ran_le _ (pi_dvd h)
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ => rfl⟩

lemma Atlas.damp_through (A : Atlas m)
    {b : Act (Torch p) W} {g : V →+ W}
    (pay : Pay (Panel.depth p) m.x b g)
    {f : U →+ V}
    (deep : ∃ k : ℕ, ran (m.y (Panel.depth p ^ k)) ≤ ran f) :
    ∃ n : ℕ, ran (b (Panel.depth p ^ n)) ≤ ran (g.comp f) := by
  obtain ⟨i,hi⟩ := pay.deep
  obtain ⟨k,hk⟩ := deep
  obtain ⟨j,hj⟩ := A.damping k
  refine ⟨j+i,?_⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,e⟩ := hi (mem_ran _ w)
  obtain ⟨u,d⟩ := hk (hj (mem_ran _ v))
  exact ⟨u,by rw [AddMonoidHom.comp_apply,d,pay.sync,e,pow_add,act_mul]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
