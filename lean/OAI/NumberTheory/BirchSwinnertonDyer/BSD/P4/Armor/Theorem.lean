module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Stage

/-!
# Rigidity from rectangles

Upgrade the interleaving of integral models to agreement
of kinetic systems. Take a bridge from log-cutoff zero and compose its
`Y` map with the inverse cutoff rise in the target. Passing to a common
higher cutoff shows that this comparison is independent of the bridge.
Bridges in the reverse direction give its inverse. See `Kinetics.accord`
for the natural isomorphism and `rigid` for the rigidity theorem.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory Filter BSDSpec Laurent Ports

namespace Kinetics

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
    {A B : Shield D K s} {F G : M.Entries S ⥤ Test ⥤ D.Obj}
    (hu : A.i.Reflects F) (hv : B.i.Reflects G) (h : A.Crosses B)
    (X : M.Entries S) (a : Test) {r t : ℝ}

/-- At any larger cutoff we can seat the kinetic system. -/
def seat (hr : 0 ≤ r) : (F.obj X).obj a ⟶ (A.i.Y X a r).room :=
  eqToHom (hu.frame X a) ≫ (A.i.yrise X a hr).arch

instance seat_iso (hr : 0 ≤ r) : IsIso (seat hu X a hr) := by
  have := A.rules.iso_yrise X a hr le_rfl
  unfold seat
  infer_instance

@[reassoc] lemma rise (hr : 0 ≤ r) (hrt : r ≤ t) :
    seat hu X a hr ≫ (A.i.yrise X a hrt).arch = seat hu X a (hr.trans hrt) := by
  unfold seat
  rw [Category.assoc]
  congr 1
  refine arch_triangle _ _ _ two fun n => ?_
  rw [← yc_self_rise, ← yc_self_rise, ← yc_self_rise]
  exact ycTrans _ _ _ _ _ _ _ _ _ _ (two_mem A.guarded)

lemma seat_zero : seat hu X a le_rfl = eqToHom (hu.frame X a) := by
  have := A.rules.iso_yrise X a le_rfl le_rfl
  rw [← cancel_mono (A.i.yrise X a (le_refl 0)).arch, rise]
  rfl

@[reassoc] lemma step {a b : Test} (e : a ≤ b) (hr : 0 ≤ r) (ht : 0 ≤ t) (g : a.Fits b r t) :
    D.coeff ((F.obj X).map (homOfLE e)) 0 ≫ seat hu X b ht =
      seat hu X a hr ≫ (A.i.ymove X e g).arch := by
  have g' : a.Fits b 0 t := ⟨fun _ => ht, fun i x hx =>
    ⟨(g.2 i x hx).1, (add_le_add_left hr x).trans (g.2 i x hx).2⟩⟩
  unfold seat
  rw [hu.step _ e g' ht, Category.assoc]
  congr 1
  symm
  refine arch_triangle _ _ _ two fun n => ?_
  rw [← yc_self_rise, yc_move A A X e g' g _ _ (two_mem A.guarded), yc_refl, Category.comp_id]

@[reassoc] lemma coeff {X Y : M.Entries S} (e : X ⟶ Y) (hr : 0 ≤ r) :
    (F.map e).app a ≫ seat hu Y a hr = seat hu X a hr ≫ (A.i.ycoeff e a r).arch := by
  unfold seat
  rw [← Category.assoc, hu.naturality, Category.assoc, Category.assoc]
  congr 1
  symm
  refine arch_square _ _ _ _ two fun n => ?_
  rw [← yc_self_rise, ← yc_self_rise, yc_coeff A A e _ _ _ _ _ (two_mem A.guarded)]

lemma fits (b : Test) (r : ℝ) : ∀ᶠ t in atTop, a.Fits b r t := by
  have c : IsCompact (tsupport (b.wind a.root)) := b.compact _
  obtain ⟨u, hu⟩ := c.bddAbove_image
    (Real.continuous_exp.mul (b.smooth _).continuous).continuousOn
  obtain ⟨v, hv⟩ := c.bddAbove
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (r + v),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop u)] with t ht htv htu
  refine ⟨fun _ => ht, fun _ x hx => ?_⟩
  have hm := subset_tsupport (b.wind a.root) (show x ∈ _ from hx.ne')
  exact ⟨le_trans (hu ⟨x, hm, rfl⟩) htu, (add_le_add_right (hv hm) _).trans htv⟩

include h in
lemma bridge (r : ℝ) : ∀ᶠ t in atTop, Nonempty (A.Bridge B X a r t) := by
  obtain ⟨ρ, _, hρ⟩ := h X
  filter_upwards [eventually_ge_atTop (r + ρ)] using hρ a r

include h in
/-- One comparison read at all seatings, via the bridges. -/
lemma exists_map : ∃ z : (F.obj X).obj a ⟶ (G.obj X).obj a,
    ∀ {r t} (hr : 0 ≤ r) (ht : 0 ≤ t) (g : A.Bridge B X a r t),
      z ≫ seat hv X a ht = seat hu X a hr ≫ g.y.arch := by
  obtain ⟨w, hw, ⟨f⟩⟩ := ((eventually_ge_atTop 0).and (bridge h X a 0)).exists
  let z := seat hu X a le_rfl ≫ f.y.arch ≫ inv (seat hv X a hw)
  have ez : z ≫ seat hv X a hw = seat hu X a le_rfl ≫ f.y.arch := by simp [z]
  refine ⟨z, fun {r t} hr ht g => ?_⟩
  -- Confirm independence: compare f and g after rising to a common v.
  obtain ⟨v, ⟨hwv, htv⟩, ⟨k⟩⟩ :=
    (((eventually_ge_atTop w).and (eventually_ge_atTop t)).and (bridge h X a r)).exists
  have p := two_mem A.guarded
  have s : f.y.arch ≫ (B.i.yrise X a hwv).arch = (A.i.yrise X a hr).arch ≫ k.y.arch := by
    refine arch_square _ _ _ _ two fun n => ?_
    rw [bridge_y f _ _ p, ← yc_self_rise, ← yc_self_rise, bridge_y k _ _ p,
      ycTrans _ _ _ _ _ _ _ _ _ _ p, ycTrans _ _ _ _ _ _ _ _ _ _ p]
  have t' : g.y.arch ≫ (B.i.yrise X a htv).arch = k.y.arch := by
    refine arch_triangle _ _ _ two fun n => ?_
    rw [bridge_y g _ _ p, ← yc_self_rise, bridge_y k _ _ p, ycTrans _ _ _ _ _ _ _ _ _ _ p]
  have := B.rules.iso_yrise X a htv ht
  clear_value z
  rw [← cancel_mono (B.i.yrise X a htv).arch, Category.assoc, Category.assoc,
    t', rise, ← rise hv X a hw hwv, ← Category.assoc, ez, Category.assoc, s, rise_assoc]

def z := (exists_map hu hv h X a).choose

@[reassoc] lemma rule (hr : 0 ≤ r) (ht : 0 ≤ t) (f : A.Bridge B X a r t) :
    z hu hv h X a ≫ seat hv X a ht = seat hu X a hr ≫ f.y.arch :=
  (exists_map hu hv h X a).choose_spec hr ht f

lemma inv (h' : B.Crosses A) : z hu hv h X a ≫ z hv hu h' X a = 𝟙 _ := by
  obtain ⟨r, hr, ⟨f⟩⟩ := ((eventually_ge_atTop 0).and (bridge h X a 0)).exists
  obtain ⟨t, ht, ⟨g⟩⟩ := ((eventually_ge_atTop 0).and (bridge h' X a r)).exists
  have p := two_mem A.guarded
  have s : f.y.arch ≫ g.y.arch = (A.i.yrise X a ht).arch := by
    refine arch_triangle _ _ _ two fun n => ?_
    rw [bridge_y f _ _ p, bridge_y g _ _ p, ← yc_self_rise, ycTrans _ _ _ _ _ _ _ _ _ _ p]
  rw [← cancel_mono (seat hu X a ht), Category.id_comp, Category.assoc,
    rule hv hu h' X a hr ht g, rule_assoc hu hv h X a le_rfl hr f, s, rise]

/- For compatibility, take high enough comparisons so everything
is happening via integral matrices, and we check the square in reductions. -/

lemma naturality {X Y : M.Entries S} (e : X ⟶ Y) :
    (F.map e).app a ≫ z hu hv h Y a = z hu hv h X a ≫ (G.map e).app a := by
  obtain ⟨t, ⟨ht, ⟨f⟩⟩, ⟨g⟩⟩ :=
    (((eventually_ge_atTop 0).and (bridge h X a 0)).and (bridge h Y a 0)).exists
  have p := two_mem A.guarded
  rw [← cancel_mono (seat hv Y a ht), Category.assoc, Category.assoc,
    rule hu hv h Y a le_rfl ht g, coeff_assoc, coeff,
    rule_assoc hu hv h X a le_rfl ht f]
  congr 1
  refine arch_square _ _ _ _ two fun n => ?_
  rw [bridge_y f _ _ p, bridge_y g _ _ p, yc_coeff _ _ _ _ _ _ _ _ p]

lemma static {a b : Test} (e : a ≤ b) :
    D.coeff ((F.obj X).map (homOfLE e)) 0 ≫ z hu hv h X b =
      z hu hv h X a ≫ D.coeff ((G.obj X).map (homOfLE e)) 0 := by
  obtain ⟨u, u0, ⟨f⟩⟩ := ((eventually_ge_atTop 0).and (bridge h X a 0)).exists
  obtain ⟨v, v0, k⟩ := ((eventually_ge_atTop 0).and (fits a b 0)).exists
  obtain ⟨t, ⟨t0, l⟩, ⟨g⟩⟩ :=
    (((eventually_ge_atTop 0).and (fits a b u)).and (bridge h X b v)).exists
  have p := two_mem A.guarded
  rw [← cancel_mono (seat hv X b t0), Category.assoc, Category.assoc,
    rule hu hv h X b v0 t0 g, step_assoc hu X e le_rfl v0 k, step hv X e u0 t0 l,
    rule_assoc hu hv h X a le_rfl u0 f]
  congr 1
  refine arch_square _ _ _ _ two fun n => ?_
  rw [bridge_y f _ _ p, bridge_y g _ _ p, yc_move _ _ _ e k l _ _ p]

include h in
lemma accord (h' : B.Crosses A) : A.Accord B := by
  intro hk F G u v hF hG
  refine ⟨NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun a => {
      hom := z u v h X a
      inv := z v u h' X a
      hom_inv_id := inv u v h X a h'
      inv_hom_id := inv v u h' X a h
    }) ?_) ?_, ?_⟩
  · intro a b e
    refine (hk _ _ (hF X) (hG X) e (z u v h X a) (z u v h X b) ?_).mpr (static u v h X e.le)
    intro c g hg
    refine ⟨z u v h X c, ?_⟩
    simpa only [(hF X).fixed _ hg.2.1, (hG X).fixed _ hg.2.1] using! static u v h X g.le
  · intro X Y e
    ext a
    exact naturality u v h a e
  · intro X a t ht f
    rw [← seat_zero u X a]
    exact rule u v h X a le_rfl ht f

end Kinetics

/-- Arithmetic rigidity: interleaving and accord. -/
public theorem rigid : Rigid := by
  intro P L C D K M S s A B ha hb
  have h := interleave A B ha hb
  exact ⟨h, Kinetics.accord h.crosses (interleave B A hb ha).crosses⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
