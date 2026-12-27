module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Shard

/-!
# Testing a lifted tile by raw stars

`drop`: on a fitted lift, a sector-level reading, with coefficient
frame change inserted on entry. As the centered windows rise, these
tests suffice on the pro-lift (by thick/thin sandwich).
We give an abstract transition lemma for a compatible face
change and/or deck shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile

variable {J : Finset ℝ} {s t : Faces J} {i j : ℝ}
variable {W V : Coloring} {a : ℝ → Tile p W} {b : ℝ → Tile p V}

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {Z : C} {U : Atelier J p}
variable {A : U.Key s} {B : U.Key t}
variable (N : Camera J I p Z)

namespace Camera
open Back

variable {P Q R : Runs I p}

/-- Input to a tile from the full face roll (no sector cut). -/
def input (s) (a : ℝ → Tile p W) : Pro.const.obj (N.X (N.full s)) ⟶ N.lift s a :=
  Pro.const.map (N.r (N.full_at s a)) ≫ N.emit s a

@[reassoc] lemma entry_input (s) (a : ℝ → Tile p W) :
    Pro.const.map (N.entry (N.full s)) ≫ N.input s a = (N.board W).leg s a := by
  rw [input, ← Category.assoc,← Pro.const.map_comp,N.entry_r]

@[reassoc] lemma input_fly (f : N.Op) (h : Raid s a t b) :
    N.input s a ≫ N.fly f h =
      Pro.const.map (N.fire f (N.full_mono h.le)) ≫ N.input t b := by
  rw [input,Category.assoc,N.emit_fly,← Category.assoc,← Pro.const.map_comp,N.r_fire,
      input,← Category.assoc (Pro.const.map (N.fire _ (N.full_mono h.le))),
      ← Pro.const.map_comp,N.fire_r]

variable {α : Tag p W s} {β : Tag p V t}

lemma at_shard (ha : α.Covers a) :
    N.atRow s a ≤ N.shardRow α :=
  N.mask_le le_rfl (fun _ hi => (ha.mask hi).le)

lemma shard_at_le (ha : α.Covers a) :
    N.shardRow α ≤ N.atRow s a :=
  N.mask_le le_rfl (fun _ hi => (ha.mask hi).ge)

lemma shard_raid (h : Raid s a t b) (ha : α.Covers a) (hb : β.Covers b) :
    N.shardRow α ≤ N.shardRow β :=
  (N.shard_at_le ha).trans ((N.raid h).trans (N.at_shard hb))

instance input_epi : Epi (N.input s a) := by
  let α := tag s a
  have ha : α.Covers a := Tag.covers s a
  have : Epi (N.r (N.full_at s a)) := by
    refine epi_of_epi_fac (show
      (N.r (N.at_shard ha) ≫ N.shine α) ≫ N.r (N.full_at s a) = 𝟙 _ from ?_)
    have h := congrArg (fun f => N.r (N.at_shard ha) ≫ f ≫ N.r (N.shard_at_le ha))
      (N.shine_spot α)
    dsimp only [Back.spot] at h
    rw [Category.assoc, N.two, Category.id_comp, N.two, r_id] at h
    exact (Category.assoc ..).trans h
  unfold input; infer_instance

/-- Read on a fitted shard, after coefficient operation. -/
def drop (f : N.Op) (h : A.Fit a) (ha : α.Covers a) :
    N.lift s a ⟶ Pro.const.obj (N.shard A α) :=
  (N.shutter s a).desc (N.fire f (N.at_shard ha) ≫ N.chip A α) (by
    obtain ⟨d,k⟩ := N.lock_fuzz h
    refine ⟨d,k.trans ?_⟩
    rw [Subobject.kernel_comp, N.kernel_chip]
    exact Subobject.push_le_iff_le_pull.mp (N.fuzz_fire f _))

@[reassoc]
lemma emit_drop (f : N.Op) (h : A.Fit a) (ha : α.Covers a) :
    N.emit s a ≫ N.drop f h ha =
      Pro.const.map (N.fire f (N.at_shard ha) ≫ N.chip A α) :=
  (N.shutter s a).emit_desc ..

@[reassoc]
lemma input_drop (f : N.Op) (h : A.Fit a) (ha : α.Covers a) :
    N.input s a ≫ N.drop f h ha =
      Pro.const.map (N.fire f (N.full_mask s α.mask) ≫ N.chip A α) := by
  rw [input,Category.assoc,N.emit_drop, ← Pro.const.map_comp,r_fire_assoc]

lemma lens_factor (hw : U.Allows W) (ha : α.Covers a) (f : N.Opˣ) (d) :
    ∃ A : U.Key s, ∃ h : A.Center a, ∃ u,
      N.drop f h.fit ha ≫ u = (N.shutter s a).atD d := by
  obtain ⟨A,h,k⟩ := N.fuzz_lock hw s a d
  obtain ⟨v,z⟩ := descend_kernel (N.chip A α)
    (N.fire ↑(f⁻¹) (N.shard_at_le ha) ≫ (N.shutter s a).q d) (by
      rw [N.kernel_chip,Subobject.kernel_comp,Subobject.kernel_proj,
        ← Subobject.push_le_iff_le_pull]
      exact (N.fuzz_fire _ _).trans k)
  refine ⟨A,h,Pro.const.map v,?_⟩
  rw [← cancel_epi (N.emit s a), emit_drop_assoc, Shutter.emit_at,
      ← Pro.const.map_comp,Category.assoc,z, fire_two_assoc,Units.inv_mul,fire_one]
  rw [show N.r (le_refl _) = 𝟙 _ from N.r_id _,Category.id_comp]

lemma ext_drop (hw : U.Allows W) (ha : α.Covers a) (f : N.Opˣ)
    {X : Pro C} {u v : X ⟶ N.lift s a}
    (k : ∀ A : U.Key s, ∀ h : A.Center a, u ≫ N.drop f h.fit ha = v ≫ N.drop f h.fit ha) :
    u = v := (N.shutter s a).obj_ext fun d => by
  obtain ⟨A,h,w,e⟩ := N.lens_factor hw ha f d
  rw [← e, ← Category.assoc,k A h,Category.assoc]

section
variable {X : Pro C} (f : N.Opˣ)
variable (g : ∀ (A : U.Key s), A.Fit a → ∀ α : Tag p W s, α.Covers a →
  (X ⟶ Pro.const.obj (N.shard A α)))

/-- Creating a map to a lift from sector readings. The criterion
says: if two tests agree on the lift (after postcomposition),
they should also agree on the tentative input. -/
lemma lift_drop (hw : U.Allows W)
    (k : ∀ {A B : U.Key s} {α β : Tag p W s} {hA : A.Fit a} {hB : B.Fit a}
        {ha : α.Covers a} {hb : β.Covers a}
        {Y : Pro C} {v : _ ⟶ Y} {w : _ ⟶ Y},
        N.drop f hA ha ≫ v = N.drop f hB hb ≫ w →
        g A hA α ha ≫ v = g B hB β hb ≫ w) :
    ∃ l : X ⟶ N.lift s a, ∀ (A : U.Key s) (h : A.Fit a) (α : Tag p W s) (ha : α.Covers a),
      l ≫ N.drop f h ha = g A h α ha := by
  have hc := Tag.covers s a
  choose A h v z using N.lens_factor hw hc f
  let q d := g (A d) (h d).fit _ hc ≫ v d
  have w : ∀ ⦃d e⦄ (u : d ≤ e),
      q e ≫ Pro.const.map ((N.shutter s a).drop u) = q d := by
    intro d e u
    unfold q
    rw [Category.assoc]
    exact k (by rw [← Category.assoc,z,z,Shutter.at_drop])
  refine ⟨(N.shutter s a).lift q w, fun B hB β hb => ?_⟩
  obtain ⟨d,u,e⟩ := (N.shutter s a).factor (N.drop f hB hb)
  rw [← e,← Category.assoc,Shutter.lift_at, ← Category.comp_id (g B hB β hb)]
  unfold q
  rw [Category.assoc]
  exact k (by rw [← Category.assoc,z,e,Category.comp_id])

end

namespace Chart

variable {N} {slot next : C} (M : N.Chart A slot) (L : N.Chart B next)

/-- Input in changed coefficient frame. -/
def mark (f : N.Op) : N.X (N.full s) ⟶ slot :=
  N.fire f le_rfl ≫ M.bar

lemma epi_mark (f : N.Opˣ) : Epi (M.mark f) := by
  have := N.fire_iso f (le_refl (N.full s)) le_rfl
  unfold mark
  infer_instance

@[reassoc]
lemma mark_proj (f : N.Op) (α : Tag p W s) :
    M.mark f ≫ M.proj α = N.fire f (N.full_mask s α.mask) ≫ N.chip A α := by
  rw [mark,Category.assoc, M.bar_proj,N.fire_r_assoc]

lemma mark_drop (f : N.Op) (h : A.Fit a) (ha : α.Covers a) :
    Pro.const.map (M.mark f ≫ M.proj α) =
      N.input s a ≫ N.drop f h ha := by
  rw [mark_proj,N.input_drop]

/-- Slot transport on a target sector is by operation `g`. -/
def Travels (e : s ≤ t) (β : Tag p V t) (m : slot ⟶ next) (g : N.Op) : Prop :=
  M.bar ≫ m ≫ L.proj β =
    N.fire g (N.full_mono e) ≫ L.bar ≫ L.proj β

variable {M L} {m : slot ⟶ next} {e : s ≤ t} {g : N.Op}

lemma Travels.jump (k : Travels M L e β m g) (h : N.shardRow α ≤ N.shardRow β) :
    ∃ u, M.proj α ≫ u = m ≫ L.proj β := by
  refine M.jump _ (N.fire g h ≫ N.chip B β) ?_
  rw [k,bar_proj,N.fire_r_assoc,N.r_fire_assoc]

lemma Travels.mark (k : Travels M L e β m g) (f : N.Op) :
    M.mark f ≫ m ≫ L.proj β =
      N.fire (g*f) (N.full_mask t β.mask |>.trans' (N.full_mono e)) ≫ N.chip B β := by
  rw [Chart.mark, Category.assoc,k, L.bar_proj, N.fire_r_assoc, N.fire_two_assoc]

lemma Travels.still {B : U.Key s} {L : N.Chart B next} {β : Tag p V s}
    (k : Travels M L le_rfl β m 1) (f : N.Op) :
    M.mark f ≫ m ≫ L.proj β = L.mark f ≫ L.proj β := by
  rw [k.mark,one_mul,L.mark_proj]

/-- Comparison of readings goes through the corresponding sender
sector; it intertwines dropping and deck/facet transport of lifts
when the coefficients match. -/
lemma Travels.square (r : Raid s a t b)
    (k : Travels M L r.le β m g)
    (hA : A.Fit a) (hB : B.Fit b) (ha : α.Covers a) (hb : β.Covers b)
    {f f' v : N.Op} (h : g*f = f'*v) :
    ∃ u, M.proj α ≫ u = m ≫ L.proj β ∧
      N.drop f hA ha ≫ Pro.const.map u =
        N.fly v r ≫ N.drop f' hB hb := by
  obtain ⟨u,e⟩ := k.jump (N.shard_raid r ha hb)
  refine ⟨u,e,?_⟩
  rw [← cancel_epi (N.input s a),← Category.assoc,← M.mark_drop,
    ← Pro.const.map_comp, Category.assoc,e,k.mark,h,
    N.input_fly_assoc,N.input_drop,← Pro.const.map_comp,N.fire_two_assoc]

end Chart
end Camera
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
