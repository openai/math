module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Protect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations

/-!
# Spectator evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat Flat
open scoped Classical ENNReal

variable {P I J K : Type} [Fintype I] [Field K] {A B C D : Shape J}

namespace Stereo
variable {m : Hub J K} (g : Stereo m P)
variable (r : Pulse m) (S : Format P I)

variable {α β : Type} [Fintype α] [Fintype β]

def board (s : I → Matrix α β ℤ) (y : I × β × α) := s y.1 y.2.2 y.2.1

theorem live_cloth (s : I → Matrix α β ℤ) :
    g.play r S (fun i => cloth (s i)) =
      weight m.u r.d 0 (fun j => (g.p j).on
        (S.prod ((Format.leg (g.inc r.remote) β).prod (Format.leg (g.inc 0) α)))
        (fun y => ↑(board s y))) := by
  rw [Pinboard.play_sample]
  congr 1
  funext j
  apply (g.p j).iso
  refine { toFun := fun z => (z.1.2,z.2,z.1.1)
           invFun := fun z => ((z.2.2,z.1),z.2.1)
           agrees_iff := ?_
           val_eq := ?_ }
  · exact ⟨fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩,fun h => ⟨h.1.2,h.2,h.1.1⟩⟩
  · intro z
    rfl

open _root_.Filter Filter Topology Pulse

/-- Tag control on spectator format plus endpoints, at experiment width w. -/
structure Control (w : ℝ) : Prop where
  pos : 0 < w
  add {A B : Shape J} (x y : I → Mat A B K) :
    g.play r S (x+y) ^ w⁻¹ ≤ g.play r S x ^ w⁻¹ + g.play r S y ^ w⁻¹

theorem control {w : ℝ} (hw : 0 < w)
    (T : Finset P) (hs : S.On T) (ha : g.inc 0 ∈ T) (hb : g.inc r.remote ∈ T)
    (h : Tendsto (fun j => (g.p j).width T) m.u (𝓝 (r.d*w))) :
    g.Control r S w where
  pos := hw
  add {A B} x y := by
    have k : g.market.Band ((Deck.leg (g.inc 0) A).prod (shelf S))
        (.leg (g.inc r.remote) B) (r.d*w) :=
      ⟨fun _ => T,Eventually.of_forall fun _ =>
        ⟨(Deck.on_leg ha _ _).prod (show (shelf S).On _ T from hs), Deck.on_leg hb _ _⟩, h⟩
    have hd := r.pos
    have he := mul_pos hd hw
    rw [show w⁻¹ = r.d/(r.d*w) by field_simp]
    simp only [play_eq,Market.taste,g.market.w_rpow _ _ hd he]
    exact k.add_le he (tray x) (tray y)

theorem play_mono {a : Mat C A K} {b : Mat B D K} (ha : m.OK a) (hb : m.OK b)
    (x : I → Mat A B K) : g.play r S (fun i => a ◆ x i ◆ b) ≤ g.play r S x :=
  g.mono r S x ha.free hb.free

variable {g r S} {w : ℝ}

theorem Control.bidi (h : g.Control r S w)
    (x : I → Mat A B K) (z : I → Mat C D K) :
    g.play r S (fun i => Mat.bidi (x i) (z i)) ^ w⁻¹ ≤
      g.play r S x ^ w⁻¹ + g.play r S z ^ w⁻¹ := by
  have he : (fun i => Mat.bidi (x i) (z i)) =
      (fun i => inl A C K ◆ x i ◆ fst B D K) + (fun i => inr A C K ◆ z i ◆ snd B D K) := by
    funext i; apply ext_rows <;> simp
  have hp := (inv_pos.mpr h.pos).le
  rw [he]
  exact (h.add _ _).trans (add_le_add
    (ENNReal.rpow_le_rpow (g.play_mono r S (m.ok_inl ..) (m.ok_fst ..) _) hp)
    (ENNReal.rpow_le_rpow (g.play_mono r S (m.ok_inr ..) (m.ok_snd ..) _) hp))

end Stereo

namespace Pulse

open Pinboard

variable {m : Hub J K} (g : Stereo m P) (r : Pulse m) (S : Format P I)

theorem play_key (i : I) : g.play r S (key i) = 1 := by
  rw [play_sample]; convert weight_zero using 2
  funext j
  let t := sample g r S (key i) j
  let e : (Box.unit P).Emb t.toBox :=
    ⟨fun _ => (((),i),()), ⟨fun _ => trivial,fun _ => t.fmt.refl ..⟩⟩
  have he : t.val = e.extend (fun _ => 1) := by
    funext x
    obtain ⟨⟨⟨⟩,k⟩,⟨⟩⟩ := x
    change key i k j () () = _
    by_cases h : i = k
    · subst k
      exact (by simp [key] : _ = (1 : K)).trans (e.extend_apply (fun _ => (1:K)) ()).symm
    · rw [e.extend_of_not_mem]
      · simp [key,h]
      · exact fun ⟨_,hk⟩ => h (congrArg (fun z => z.1.2) hk)
  change g.p j (t.toBox.tensor t.val) = 0
  rw [he, TF.apply_extend]
  exact ((g.p j).scalar 1).trans (by simp)

private theorem here_sum (m : Hub J K) (A B : Shape J) :
    ((m.here A).sum (m.here B)).Free (m.here (A+B)) 1 := by
  rw [← sum_proj]
  exact (((m.here A).free_inl _).mm (m.ok_fst ..).free).add
    (((m.here A).free_inr _).mm (m.ok_snd ..).free)

variable {r g S} {w : ℝ}

abbrev Tune.eval (t : r.Tune I) (x : I → Mat A B K) :=
  t.price (m.here A) (m.here B) x

omit [Fintype I] in
private theorem moveHere {F : Col m A} {G : Col m B}
    (hf : F.Free (m.here A) 1) (hg : G.Free (m.here B) 1)
    {x : I → Mat A B K} (hx : r.Sound F G x) :
    r.Sound (m.here A) (m.here B) x ∧
      ∀ t : r.Tune I, t.eval x = t.price F G x := by
  have hy := (hx.left hf.tr).right hg; simp only [tr_one,one_mm,mm_one] at hy
  exact ⟨hy,fun t =>
    (t.budget hx hf.tr hg (by simp)).antisymm (t.budget hy hf hg.tr (by simp))⟩

private def CanRead (m : Hub J K) (x : I → Mat A B K) (i : I) :=
  ∃ u v t, (root m).Free (m.here A) u ∧ (m.here B).Free (root m) v ∧
    ∀ j, u ◆ x j ◆ v = if j=i then m.cash t • 1 else 0

variable {x : I → Mat A B K} {y : I → Mat C D K} {i : I}

omit [Fintype I] in
private theorem canRead_bidi (h : CanRead m x i ∨ CanRead m y i) :
    CanRead m (fun j => bidi (x j) (y j)) i := by
  rcases h with ⟨_,_,t,f,g,e⟩|⟨_,_,t,f,g,e⟩
  · exact ⟨_,_,t,f.mm (m.ok_fst ..).free, (m.ok_inl ..).free.mm g,by simpa⟩
  · exact ⟨_,_,t,f.mm (m.ok_snd ..).free, (m.ok_inr ..).free.mm g,by simpa⟩

variable {b : ℕ}

private theorem keyBlock (r : Pulse m) (g : Stereo m P) (S : Format P I) (i : I)
    (hb : 0 < b) (c : ℝ) :
    ∃ D, ∃ y : I → Mat D D K,
      r.Sound (m.here D) (m.here D) y ∧ CanRead m y i ∧
      g.play r S y = ENNReal.ofReal (Real.exp (c/r.d) * b) ∧
      ∀ t : r.Tune I, t.eval y = Real.exp (c/r.d) * b * t.note i := by
  let a : Mat (gray (Fin b) : Shape J) (gray (Fin b)) K := m.cash c • 1
  have va : r.bid (m.here _) (m.here _) a = ENNReal.ofReal (Real.exp (c/r.d) * b) := by
    rw [r.bid_smul _ _ (m.pays_cash c), bid_identity, Fintype.card_fin,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
  have ha : r.FiniteBid (m.here _) (m.here _) a := ⟨by rw [va]; simp⟩
  have hx : r.Sound (m.here 1) (m.here 1) (key i) := r.sound (ok_key m i)
  have f := m.free_prod_here (gray (Fin b)) 1
  obtain ⟨s,e⟩ := moveHere f f (ha.cross hx)
  refine ⟨_,_,s,?_,?_,fun t => ?_⟩
  · have h := (m.ok_stem ((⟨0,hb⟩,()) : Fin b × Unit)).free
    refine ⟨_,_,c,h.tr,h,fun j => ?_⟩
    by_cases k : j=i <;> simp [k,key,a,eq_comm (a:=i)]
  · unfold Stereo.play
    refine (le_antisymm (by simpa using g.mono r S _ f.tr f) (by simpa using g.mono r S _ f f.tr)).trans ?_
    have k := play_key g r S i; unfold Stereo.play at k
    rw [g.cross r S ha (by rw [k]; simp),va,k,mul_one]
  · rw [e,t.cross ha hx,val,va,ENNReal.toReal_ofReal (by positivity)]
    rfl

/-- Put a key block on the diagonal for each i in s. -/
private theorem guardKeys (h : g.Control r S w) (hx : r.Sound (m.here A) (m.here B) x)
    (hb : 0 < b) (c : ℝ) (s : Finset I) :
    ∃ C D, ∃ y : I → Mat C D K,
      r.Sound (m.here C) (m.here D) y ∧ (∀ i ∈ s, CanRead m y i) ∧
      g.play r S x ≤ g.play r S y ∧
      g.play r S y ^ w⁻¹ ≤ g.play r S x ^ w⁻¹ +
        s.card * ENNReal.ofReal (Real.exp (c/r.d) * b) ^ w⁻¹ ∧
      ∀ t : r.Tune I, t.eval y = t.eval x + ∑ i ∈ s, Real.exp (c/r.d) * b * t.note i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,_,hx,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C,D,y,hy,ry,ly,py,ey⟩ := ih
    obtain ⟨E,z,hz,rz,pz,ez⟩ := keyBlock r g S i hb c
    obtain ⟨hw,e⟩ := moveHere (here_sum m _ _) (here_sum m _ _) (hy.bidi hz)
    refine ⟨_, _, _, hw, fun j hj => canRead_bidi ?_, ly.trans ?_, (h.bidi ..).trans ?_, fun t => ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|k
      · exact Or.inr rz
      · exact Or.inl (ry _ k)
    · simpa using g.play_mono r S (m.ok_fst ..) (m.ok_inl ..) (fun j => bidi (y j) (z j))
    · rw [pz,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      exact add_le_add py le_rfl
    · rw [e,t.bidi hy hz,← Tune.eval,← Tune.eval,ey,ez,Finset.sum_insert hi]
      abel

/-- Pinning a comparison in the actual experiment. Returns a
positive cost v (spectator price of diagonal Q by construction),
its bound, and the two promised inequalities. -/
theorem play_pin (h : g.Control r S w) (hx : r.Sound (m.here A) (m.here B) x)
    (hy : r.Sound (m.here C) (m.here D) y) {a s : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (px : g.play r S x = ENNReal.ofReal s) (py : g.play r S y = ENNReal.ofReal a)
    (hb : 0 < b) (c : ℝ) :
    ∃ v : ℝ, 0 < v ∧
      v ≤ (s^w⁻¹ + Fintype.card I * (Real.exp (c/r.d) * b)^w⁻¹)^w ∧
      ∃ t : r.Tune I, a / v ≤ t.eval y ∧
        t.eval x + ∑ i, Real.exp (c/r.d) * b * t.note i ≤ 1 := by
  obtain ⟨E,F,z,hz,rz,lz,pz,ez⟩ := guardKeys h hx hb c Finset.univ
  rw [px] at lz pz
  have hw := h.pos
  have k : g.play r S z ≤ ENNReal.ofReal
      ((s^w⁻¹ + Fintype.card I * (Real.exp (c/r.d) * b)^w⁻¹)^w) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hw.le, ENNReal.ofReal_add
      (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hs.le (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ← ENNReal.rpow_inv_rpow (x:=g.play r S z) hw.ne']
    exact ENNReal.rpow_le_rpow pz hw.le
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top k
  have hv := ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr hs).trans_le lz).ne' hfin
  obtain ⟨t,d,e⟩ := tuner g S hy hz (fun i => rz _ (Finset.mem_univ i))
    ha.le hv py (by rw [ENNReal.ofReal_toReal hfin])
  refine ⟨_,hv,?_,t,d,by rw [← ez]; exact e⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) k

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
