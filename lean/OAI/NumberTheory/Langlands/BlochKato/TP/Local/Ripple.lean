module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Riser
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Exhibit

/-!
# The lens burst as a strict chart relation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


namespace Local

namespace Ripple
open Studio.Fabric Studio.Lens Filter

def Posts (x : F.A) (y : F.slot K d) : Prop :=
  ∃ hx : x ∈ (F.w d).space, (F.rf K d).f ⟨x,hx⟩ = y

variable {F}

namespace Posts
variable {x x' : F.A} {y y' : F.slot K d}

section
omit [IsOrderedAddMonoid D]

theorem exists_rep (y : F.slot K d) : ∃ x, Posts F x y := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := F.rf_surj K d y
  exact ⟨x,hx,rfl⟩

theorem sub (h : Posts F x y) (g : Posts F x' y') : Posts F (x-x') (y-y') := by
  obtain ⟨hx,rfl⟩ := h
  obtain ⟨gx,rfl⟩ := g
  exact ⟨sub_mem hx gx,(F.rf K d).f.map_sub ⟨x,hx⟩ ⟨x',gx⟩⟩

theorem smul (h : Posts F x y) (b : E.R) : Posts F (b • x) (b • y) := by
  obtain ⟨hx,rfl⟩ := h
  exact ⟨(F.w d).space.smul_mem b hx,(F.rf K d).f.map_smul b ⟨x,hx⟩⟩

theorem null (h : Posts F x y) : y = 0 ↔ x ∈ (F.den K d).space := by
  obtain ⟨hx,rfl⟩ := h
  exact F.rf_zero K d _

theorem res (h : Posts F x y) (j : F.Covers K L) : Posts F x ((j.map d).f y) := by
  obtain ⟨hx,rfl⟩ := h
  exact ⟨hx,(j.map_rf d _).symm⟩

end

theorem up (h : Posts F x y) (le : d ≤ c) : Posts F x ((F.up K le).f y) := by
  obtain ⟨hx,rfl⟩ := h
  exact ⟨F.mono le hx,(F.up_rf K le ⟨x,hx⟩).symm⟩

theorem carry (h : Posts F x y) {g} (t : F.Carries F g a) (le : d+a ≤ c) :
    Posts F (g.f x) (((t.op K).map le).f y) := by
  obtain ⟨hx,rfl⟩ := h
  exact ⟨F.mono le (t d hx),(t.map_rf K le ⟨x,hx⟩).symm⟩

end Posts

variable {M : Type} [AddCommGroup M] [Module E.R M]
variable (σ : Score D) (f : T E.R M ⟶d F.A) {n : ℕ}

/-- Concurrent readings through input coordinates and target window. -/
def Echo (x : ∀ i : Dot n, F.slot K (d+σ.bill i)) (y : F.slot K d) : Prop :=
  ∃ z, (∀ i, Posts F (f.f (eta E.R M (z i))) (x i)) ∧
    Posts F (f.f (burst E.R M n z)) y

variable {σ f}
variable {P : D → Submodule E.R M} (h : F.Reveals σ P f)

namespace Echo

variable {x x' : ∀ i : Dot n, F.slot K (d+σ.bill i)} {y y' : F.slot K d}
section
omit [IsOrderedAddMonoid D]

theorem sub (u : Echo σ f x y) (v : Echo σ f x' y') : Echo σ f (x-x') (y-y') := by
  obtain ⟨a,w,s⟩ := u
  obtain ⟨b,r,t⟩ := v
  exact ⟨a-b,fun i => by simpa using (w i).sub (r i), by simpa using s.sub t⟩

theorem smul (u : Echo σ f x y) (b : E.R) : Echo σ f (b • x) (b • y) := by
  obtain ⟨a,w,s⟩ := u
  exact ⟨b • a,fun i => by simpa using (w i).smul b, by simpa using s.smul b⟩

theorem res (u : Echo σ f x y) (j : F.Covers K L) :
    Echo σ f (fun i => (j.map _).f (x i)) ((j.map d).f y) := by
  obtain ⟨a,w,s⟩ := u
  exact ⟨a,fun i => (w i).res _,s.res _⟩

include h

theorem null (u : Echo σ f x y) : y = 0 ↔ ∀ i, x i = 0 := by
  obtain ⟨z,w,s⟩ := u
  rw [s.null,h.burst_den]
  exact forall_congr' fun i => (w i).null.symm

theorem eq (u : Echo σ f x y) (v : Echo σ f x' y') (e : ∀ i, x i = x' i) :
    y = y' := by
  rw [← sub_eq_zero, (u.sub v).null h]
  exact fun i => sub_eq_zero.mpr (e i)

theorem wager_le (u : Echo σ f x y) (i) :
    E.wager (x i) ≤ E.wager y := by
  apply E.valid.anti
  intro a ha
  exact ((u.smul (E.of a)).null h).mp ha i
end

theorem up (u : Echo σ f x y) (le : d ≤ c) :
    Echo σ f (fun i => (F.up K (add_le_add_left le _)).f (x i)) ((F.up K le).f y) := by
  obtain ⟨a,w,s⟩ := u
  exact ⟨a,fun i => (w i).up _,s.up _⟩

theorem shifted {σ : Score D} (le : d+a ≤ c) (i : Dot n) :
    d + σ.bill i + a ≤ c + σ.bill i := by
  rw [add_right_comm]; exact add_le_add_left le _

theorem carry (u : Echo σ f x y) {g} (t : F.Carries F g a) (le : d+a ≤ c)
    (sync : ∃ b : Module.End E.R M, ∀ z, g.f (f.f z) = f.f ((Lens.map b).f z)) :
    Echo σ f (fun i => ((t.op K).map (shifted le i)).f (x i))
      (((t.op K).map le).f y) := by
  obtain ⟨b,h⟩ := sync
  obtain ⟨z,w,s⟩ := u
  exact ⟨fun i => b (z i),fun i =>
    by simpa only [h,map_eta] using (w i).carry t (shifted le i),
    by simpa only [h,map_burst] using s.carry t le⟩

include h

theorem comp (u : Echo σ f x y) (v : Echo σ f x' y') (r : F.Op F K 0)
    {g} (t : F.Carries F g a) (w : F.Waive K a)
    (pay : r.pay w.nonneg = t.op K)
    (sync : ∃ b : Module.End E.R M, ∀ z, g.f (f.f z) = f.f ((Lens.map b).f z))
    (sq : ∀ i, x' i = (r.diag _).f (x i)) :
    y' = (r.diag d).f y := by
  have uu := u.carry t le_rfl sync
  rw [← pay] at uu
  have le : d ≤ d+a := le_add_of_nonneg_right w.nonneg
  apply (w.bij_of le le_rfl).injective
  rw [Op.diag,Op.post_apply]
  exact (v.up le).eq h uu fun i => by rw [sq,Op.diag,Op.post_apply,Op.pay_map]
end Echo

/-- Can lift cycles of slot to cycles of numerator. -/
def Hits (F : Fabric E.R D) (K : Set D) (d : D) : Prop :=
  Surjective ((F.rf K d).cycles 0)

include h
section
omit [IsOrderedAddMonoid D]

theorem posts_source (hit : Hits F K d) (x : sheet F K d) :
    ∃ z ∈ P d, Posts F (f.f (eta E.R M z)) x.val := by
  obtain ⟨a,rfl⟩ := hit x
  obtain ⟨⟨y,hy⟩,rfl⟩ := (F.Wcycles d).surjective a
  rw [h.W] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨z,hz, (h.eta_w d z).mpr hz,rfl⟩

theorem echo_source
    (hit : ∀ i : Dot n, Hits F K (d+σ.bill i)) (x : ∀ i : Dot n, sheet F K (d+σ.bill i)) :
    ∃ y, Echo σ f (fun i => (x i).val) y := by
  choose z hz w using fun i => posts_source h (hit i) (x i)
  exact ⟨_,z,w,(h.burst_w ..).mpr hz,rfl⟩

theorem riser (hit : ∀ i : Dot n, Hits F K (d+σ.bill i)) :
    ∃ r : Riser F K (fun i : Dot n => d+σ.bill i) d,
      ∀ x, Echo σ f (fun i => (x i).val) (r.f x) := by
  choose g hg using echo_source h hit
  have sub x y : g (x-y) = g x - g y :=
    (hg _).eq h ((hg x).sub (hg y)) (fun _ => rfl)
  let r : Riser F K (fun i : Dot n => d+σ.bill i) d :=
    { f :=
      { toFun := g
        map_add' := fun x y => sub_eq_iff_eq_add.mp (by rw [← sub,add_sub_cancel_right])
        map_smul' := fun b x => (hg _).eq h ((hg x).smul b) (fun _ => rfl) }
      strict := fun j x => ((hg x).res j).null h }
  exact ⟨r,hg⟩

theorem posts_sheet (z) (hz : z ∈ P d) :
    ∃ x : sheet F K d, Posts F (f.f (eta E.R M z)) x.val :=
  ⟨((F.rf _ _).cycles _) (F.Wcycles d ⟨_,(h.eta_W _ _).mpr hz⟩),
    (h.eta_w ..).mpr hz,rfl⟩

theorem echo_high {Q : D → Prop} (good : ∀ᶠ a in σ.late, Q (d+a))
    (x : F.slot K d) :
    ∃ n, (∀ i : Dot n, Q (d+σ.bill i)) ∧
      ∃ y : ∀ i : Dot n, sheet F K (d+σ.bill i), Echo σ f (fun i => (y i).val) x := by
  obtain ⟨m,q⟩ := σ.late_iff.mp good
  obtain ⟨y,hy,rfl⟩ := Posts.exists_rep x
  obtain ⟨n,hn,z,rfl⟩ := ((eventually_ge_atTop m).and (h.late hy)).exists
  choose v hv using fun i => posts_sheet (K:=K) h _ ((h.burst_w ..).mp hy i)
  exact ⟨n,q _ hn,v,z,hv,hy,rfl⟩

theorem firm (firm : ∀ᶠ a in σ.late, E.Firm (sheet F K (d+a))) :
    E.Firm (F.slot K d) := by
  intro x hx
  obtain ⟨n,w,y,v⟩ := echo_high (Q:=fun c => E.Firm (sheet F K c)) h firm x
  apply (v.null h).mpr
  intro i
  have le := v.wager_le h i
  rw [hx] at le
  have z := E.wager_inj (sheet F _ _).subtype Subtype.val_injective (y i)
  rw [w i _ (z.symm.trans (le_bot_iff.mp le))]
  rfl

end

variable {G : Globe} {m : Pin →+o D}

theorem tested (A : Act G F m) (cl : Clear F m) (k : Focus F m (⊤ : Spot p) K)
    (sync : ∀ a, ∃ b : Module.End E.R M,
      ∀ z, (A.run a).f (f.f z) = f.f ((Lens.map b).f z))
    {good : D → Prop} (late : ∀ d, ∀ᶠ a in σ.late, good (d+a) ∧ Hits F K (d+a)) :
    A.Tested cl k good := by
  intro d x
  obtain ⟨n,q,y,v⟩ := echo_high (Q:=fun c => good c ∧ Hits F K c) h (late d) x
  obtain ⟨r,e⟩ := riser h (fun i => (q i).2)
  refine ⟨Dot n,inferInstance,_,r,(fun i => (q i).1),?_,y,(e y).eq h v (fun _ => rfl)⟩
  intro i j z
  exact (e z).comp h (e _) _ (A.carries (G.pays_op i j))
    (k.arch cl (G.charge_nonneg i j)) (A.pen_pay cl k i j) (sync _) (fun _ => rfl)
