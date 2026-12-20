module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Pan
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Map
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Limit
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
Proof of pan service. Compose diagonal UP links with the return span;
the middle witnesses are cuts on the `up` image, mapping out to cuts
with given representatives and back to the output of our relation.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Pan
open Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

section
variable [UPTheory] {W : Coh} [W.Core] {U : Ultrafilter ℕ}
variable {V D : Coh} [V.Core] [D.Core] [D.Dense] [D.Trimmed]
variable {L : Ultra U (fun _ => W) V} {δ : L.Const}
variable (r : Return δ.toStrong D)
variable {T P : W.G.Ob} {x y : ℕ → W.G.Cut} {X Y : W.G.Cut}

private def rel (T : W.G.Ob) (x : ℕ → W.G.Cut) (X : W.G.Cut) : Prop :=
  ∃ X', X' ≤ (r.up.g.ob T).full ∧
    (δ.link T).Cut x (r.via.g.cut X') ∧ r.back.g.cut X' = X

private lemma rel_const (h : X ≤ T.full) :
    rel r T (fun _ => X) (r.roundtrip.g.cut X) :=
  ⟨r.up.g.cut X, r.up.g.cut_le_fullT h,
    by rw [r.out.g_cut]; exact δ.const_cut h,
    r.roundtrip_eq.g_cut X⟩

private lemma rel_inf :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊓ y i) (X ⊓ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊓ b, inf_le_of_left_le ha, ?_, r.back.g.cut_infT ha hb⟩
  rw [r.via.g.cut_infT ha hb]
  exact hx.inf hy

private lemma rel_sup :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊔ y i) (X ⊔ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊔ b, sup_le ha hb, ?_, r.back.g.cut_sup ..⟩
  rw [r.via.g.cut_sup]
  exact hx.sup hy

private lemma rel_mul :
    rel r T x X → rel r P y Y → rel r (T * P) (fun i => x i * y i) (X * Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a * b, ?_, ?_, r.back.g.cut_mul ..⟩
  · rwₒ [r.up.g.ob_mul]; wt
  rw [r.via.g.cut_mul, δ.link_mul]
  exact hx.mul hy

private lemma rel_map {f} (hf : f :ₒ T ⟶ P) :
    rel r T x X → rel r P (fun i => f.map (x i)) ((r.roundtrip.g.arr f).map X) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).map a, by wt, ?_, ?_⟩
  · rwₒ [r.via.g.cut_map, r.out.g_arr]
    exact (δ.const_arr hf).map hx
  · rwₒ [r.back.g.cut_map, r.roundtrip_eq.g_arr]

private lemma rel_comap {f} (hf : f :ₒ T ⟶ P) :
    rel r P y Y → rel r T (fun i => f.comap (y i)) ((r.roundtrip.g.arr f).comap Y) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).comap a, by wt, ?_, ?_⟩
  · rwₒ [r.via.g.cut_comap, r.out.g_arr]
    exact (δ.const_arr hf).comap hx
  · rwₒ [r.back.g.cut_comap, r.roundtrip_eq.g_arr]

private lemma rel_mono :
    rel r T x X → rel r T y Y → (∀ᶠ i in U, x i ≤ y i) → X ≤ Y := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩ h
  apply r.back.g.cut_mono
  exact (r.via.g.cut_le_cut (by wt) ha hb).mp (hx.mono hy h)

private lemma rel_le :
    rel r T x X → X ≤ (r.roundtrip.g.ob T).full := by
  rintro ⟨a, ha, _, rfl⟩
  rw [← r.roundtrip_eq.g_ob]
  exact r.back.g.cut_le_fullT ha

private lemma rel_len :
    rel r T x X → Tendsto (fun i => OAI.NumberTheory.HeckeWeil.AR.len (x i)) U (𝓝 (OAI.NumberTheory.HeckeWeil.AR.len X)) := by
  rintro ⟨a, ha, hx, rfl⟩
  rw [r.back.g.len_cut (by wt) ha, ← r.via.g.len_cut (by wt) ha]
  exact hx.len

private lemma rel_cheap {A}
    (ha : W.Neutral A) (hc : W.Cheap A U x) (hx : ∀ᶠ i in U, x i ≤ (W.η.ob A).full) :
    ∃ X, rel r (W.η.ob A) x X ∧ W.Clear (r.roundtrip.c.ob A) X := by
  -- Upstairs (`V`) representative is clear by relaxation.
  let t := δ.link (W.η.ob A)
  have cl : V.Clear (δ.c.ob A) (t.cut x) := by
    obtain ⟨y, hy, hxy, hd⟩ := hc.approx ha
    have cy : t.Cut y (t.cut y) := t.cut_self (.of_forall fun i => (hy i).le)
    have e := tendsto_nhds_unique ((t.cut_self hx).dist cy) hxy
    obtain ⟨reg, nn⟩ := (δ.blink ha.bundle).lower_bound cy (.of_forall hy) hd
      (.of_forall fun _ => le_rfl)
    rw [dist_eq_zero.mp e]
    exact reg.clear_of_nonneg (δ.neutral ha) nn
  -- Through trim (`D`), then back.
  rw [← r.out.c_ob] at cl
  obtain ⟨B, hB, e⟩ := r.via.liftReg cl.reg
  have cb : D.Clear (r.up.c.ob A) B :=
    ⟨hB, r.up.neutral ha, by rw [← r.via.deg hB, e, cl.eq]⟩
  refine ⟨_, ⟨B, ?_, ?_, rfl⟩, ?_⟩
  · rw [← r.up.eta_ob]
    exact hB.le
  · rw [e]
    exact t.cut_self hx
  · rw [← r.roundtrip_eq.c_ob]
    exact r.back.clear cb

private lemma rel_spect {A B} {n : ℕ} {d : ℕ → W.G.Cut} {k k' : ℕ → Fin n → W.G.Cut} {s}
    {E} {K K' : Fin n → W.G.Cut} {S}
    (ha : W.Bundle A) (hb : W.Bundle B)
    (hd : rel r (W.η.ob A * W.η.ob B) d E)
    (hk : ∀ j, rel r (W.η.ob A) (fun i => k i j) (K j))
    (hk' : ∀ j, rel r (W.η.ob A) (fun i => k' i j) (K' j))
    (hs : Tendsto s U (𝓝 S))
    (h : ∀ᶠ i in U, SpectBound (W.η.ob A) (W.η.ob B) (d i) (k i) (k' i) (s i)) :
    SpectBound (r.roundtrip.g.ob (W.η.ob A)) (r.roundtrip.g.ob (W.η.ob B)) E K K' S := by
  obtain ⟨a, hda, cda, rfl⟩ := hd
  choose b hb₁ cb eb using hk
  choose b' hb₂ cb' eb' using hk'
  have lift := r.spect (r.up.bundle ha) (r.up.bundle hb)
  rw [r.up.eta_ob, r.up.eta_ob] at lift
  rw [← r.roundtrip_eq.g_ob, ← r.roundtrip_eq.g_ob,
    ← funext eb, ← funext eb']
  apply lift (K := b) (K' := b')
  rwₒ [r.up.g.ob_mul] at hda
  apply SpectBound.reflect r.via.g hda hb₁ hb₂
  rw [r.out.g_ob, r.out.g_ob]
  rw [δ.link_mul] at cda
  exact SpectBound.limit (δ.link (W.η.ob A)) (δ.link (W.η.ob B)) cda cb cb' hs h

private def fromReturn : Pan W U where
  ret := r.roundtrip
  Rep := rel r
  const := rel_const r
  inf := rel_inf r
  sup := rel_sup r
  mul := rel_mul r
  map := rel_map r
  comap := rel_comap r
  mono := rel_mono r
  le := rel_le r
  len := rel_len r
  cheap := rel_cheap r
  spect := rel_spect r

end

public theorem theory [UPTheory] [Limit.Theory.{0}] [Limit.DiagTheory.{0}] [ReturnTheory.{0}] :
    Theory where
  exists_pan W _ _ U _ _ h := by
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨δ⟩ := Limit.DiagTheory.nonempty L (fun _ => Strong.id W)
    obtain ⟨_, _, _, _, r, hr⟩ := ReturnTheory.returns L δ h
    exact ⟨fromReturn r, hr⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Pan
