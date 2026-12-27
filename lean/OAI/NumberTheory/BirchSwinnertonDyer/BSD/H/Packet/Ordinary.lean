module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Sector

@[expose] public section
noncomputable section

/-!
Ordinary slot: sense one cube on one lane. This is also the fixed anchor
for arithmetic interval charging.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField Real

/-- Ready full stock. -/
lemma fresh (F : Type) [Field F] [NumberField F] [Places F]
    (A : Type) [Finite A] [Nonempty A] (e : Axis) :
    ∃ X : Stock F A, X.Ready e ∧ X.entropy e.val = log (Nat.card A) ∧ X.height ≤ 0 := by
  refine ⟨_,(Stock.full F A).ready_promote e,?_,?_⟩
  · rw [Stock.entropy_promote,Stock.entropy_full,e.prop,one_mul]
  · exact ((Stock.full F A).height_promote _).trans (by rw [Stock.height_full])

variable {F K A : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    (g : K →ₐ[ℚ] F) {β : Basis K} {R : ℝ}

local notation "d" => (Module.finrank ℚ K : ℝ)

lemma House.abs {x : 𝓞 K} {W : ℝ} (h : House x W) (v : IPlace F) :
    v.abs (g x) ≤ W := by
  apply (Places.infinite_spec v _).trans_le
  rw [← InfinitePlace.norm_embedding_eq]
  exact h ((Places.arch v).embedding.toRatAlgHom.comp g)

/-- Sense any bounded finite alphabet at the vanilla charge. -/
lemma sense [Finite A] [Nonempty A]
    (x : A → 𝓞 K) (W : ℝ) (hw : 0 ≤ W) (hx : ∀ a, House (x a) (exp W))
    (e : Axis) (I : Band) :
    ∃ Y : Stock F A, Y.Ready e ∧ Y.Tagged e g I 1 x ∧
      log (Nat.card A) - I.len ≤ Y.entropy e.val ∧
      Y.height ≤ W * I.mass + 1/I.a := by
  let s : Sensor F A := {
    I := Unit
    z _ a := g (x a)
    integral _ a (v : FPlace F) := (v.norm_le_one_iff _).mpr
      (v.toPrime.valuation_le_one (⟨_,IsIntegral.map g (x a).property⟩ : 𝓞 F))
    axis := e
    band _ := I
    certs b := Sensor.vanilla b (fun _ _ => W) (fun _ a => (hx a).abs g) (fun _ => 0)
  }
  obtain ⟨X,r,eq,h⟩ := fresh F A e
  refine ⟨X.install id s,X.ready_install ..,
    Stock.tagged_install id s () (fun _ _ => rfl),?_,?_⟩
  · rw [← eq,sub_le_comm]
    exact (X.entropy_install id s r).trans_eq (by simp [s])
  · have bill := X.height_install id s
    apply (bill.trans (add_le_of_nonpos_left h)).trans
    apply (le_abs_self _).trans
    apply (X.install_adm id s).charge_le.trans_eq
    simp [Sensor.ceiling, Sensor.slack, Sensor.fee, Sensor.cert, s, Sensor.vanilla,
      arch_const, abs_of_nonneg hw]

theorem cube_slot (gr : Grain β R) (e : Axis) (I : Band)
    (n : ℕ) (hn : 0 < n) :
    ∃ q, Possible β g ⟨.full e,⟨I,1⟩,n⟩ q ∧
      d * log n - I.len ≤ q.E ∧ q.h ≤ (log n + R) * I.mass + 1/I.a := by
  have pn : (1:ℝ) ≤ n := by exact_mod_cast hn
  let A := {x // InCube β n x}
  have : Finite A := InCube.finite β n
  have : Nonempty A := ⟨⟨0,InCube.zero _ _ hn⟩⟩
  obtain ⟨Y,-,tag,en,ht⟩ := sense (A := A) g Subtype.val (log n + R)
    (add_nonneg (log_nonneg pn) gr.pos.le)
    (fun a => by rw [exp_add,exp_log (by linarith)]; exact gr.cube a.prop) e I
  let x (a : A) (_ : Unit) := a.val
  have inj : Set.InjOn x Y.values := fun _ _ _ _ h => Subtype.ext (congrFun h ())
  have s : Shows β g ⟨.full e,⟨I,1⟩,n⟩ Y x :=
    ⟨fun _ h => (Finset.notMem_empty _ h).elim,fun a _ _ => a.prop,fun _ => tag⟩
  obtain ⟨q,p,qe,qh⟩ := s.possible
  rw [Y.entropy_map_eq _ inj] at qe
  simp [size] at qe qh
  rw [InCube.card,Nat.cast_pow,log_pow] at en
  exact ⟨q,p,en.trans_eq qe.symm,qh.trans ht⟩

/-- Ordinary slot estimate, with the normalized excess. -/
theorem ordinary (gr : Grain β R) (e : Axis) (I : Band) (hi : I.b ≤ 2*I.a)
    (n : ℕ) (hn : 0 < n) :
    let r : Request := ⟨.full e,⟨I,1⟩,n⟩
    ∃ q, Possible β g r q ∧ r.D d q ≤ 0 ∧ I.a * r.X d q ≤ 4*R := by
  obtain ⟨q,p,en,ht⟩ := cube_slot g gr e I n hn
  refine ⟨q,p,by simpa [Request.D, Request.U, Request.width, Stamp.len,
      Sector.share_full] using en,?_⟩
  have one : 1 ≤ d := one_le_deg _
  have dp : 0 < d := zero_lt_one.trans_le one
  have len : I.len ≤ d :=
    (log_le_sub_one_of_pos (div_pos I.pos_b I.pos)).trans
      (by linarith [(div_le_iff₀ I.pos).mpr hi])
  have a : log n - 1 ≤ q.E/d := (le_div_iff₀ dp).mpr (by linarith)
  have cost := mul_le_mul_of_nonneg_left a I.mass_pos.le
  rw [← mul_div_assoc, ← div_mul_eq_mul_div] at cost
  have upper : I.mass ≤ 1/I.a := sub_le_self _ (one_div_nonneg.mpr I.pos_b.le)
  simp only [Request.X, Stamp.mass, Nat.cast_one, one_mul]
  rw [← le_div_iff₀' I.pos]
  calc
    _ ≤ (R+1) * I.mass + 1/I.a := by linarith only [cost,ht]
    _ ≤ (R+1) * (1/I.a) + 1/I.a :=
      add_le_add (mul_le_mul_of_nonneg_left upper (by linarith [gr.pos])) le_rfl
    _ ≤ _ := by
      rw [← mul_div_assoc,mul_one,← add_div]
      exact div_le_div_of_nonneg_right (by linarith [gr.one_le]) I.pos.le

variable (F) in
theorem fixed_anchor (e : Axis) (β : Basis K) (I : Band)
    (ha : I.a = 1) (hb : I.b = 3/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : K →ₐ[ℚ] F) (n : ℕ), 0 < n →
      ∃ q, Possible β g ⟨.full e,⟨I,1⟩,n⟩ q ∧
        d * log n - I.len ≤ q.E ∧
        q.h - (I.mass / d) * q.E ≤ C := by
  obtain ⟨R,gr⟩ := Grain.exists_for β
  refine ⟨4*R,mul_pos (by norm_num) gr.pos, fun g n hn => ?_⟩
  simpa [Request.X, Request.D, Request.U, Request.width, Stamp.len, Stamp.mass,
      Sector.share_full, ha] using ordinary g gr e I (by linarith) n hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
